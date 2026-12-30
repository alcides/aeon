"""Actual installed scalar/Array/NDArray CPU LLVM backend and no-fallback controls.

Positive width/rounding cases differ from ordinary interpretation and
the direct probe independently witnesses actual LLVM machine-code calls.
Never execute unsafe source JIT division/recursion controls; only
source --check is compared for these explicitly bounded native guards.
"""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from native_check_cli import alpha_diagnostic

REPO = Path(__file__).resolve().parents[2]


def cases():
    return [
        ("add", "@llvm\ndef add(x:Int)(y:Int):Int:=x+y; def main(u:Int):Unit:=print (add 5 7);", "12\n"),
        ("wrap", "@llvm\ndef inc(x:Int):Int:=x+1; def main(u:Int):Unit:=print (inc 2147483647);", "-2147483648\n"),
        ("abi", "@llvm\ndef identity(x:Int):Int:=x; def main(u:Int):Unit:=print (identity 4294967297);", "1\n"),
        ("large-literal", "@llvm\ndef f(x:Int):Int:=2147483648; def main(u:Int):Unit:=print (f 1);", "-2147483648\n"),
        (
            "wide",
            "@llvm\ndef half(x:Int):Int:=let t:=x+1 in t/2; def main(u:Int):Unit:=print (half 2147483647);",
            "1073741824\n",
        ),
        (
            "phi-wrap",
            "@llvm\ndef half(x:Int):Int:=let t:=if x>0 then x+1 else 0 in t/2; def main(u:Int):Unit:=print (half 2147483647);",
            "-1073741824\n",
        ),
        (
            "floor",
            "@llvm\ndef div(x:Int)(y:{v:Int | v!=0}):Int:=x/y; def main(u:Int):Unit:=let p:=print (div (0-7) 3) in print (div 7 (0-3));",
            "-3\n-3\n",
        ),
        (
            "mod",
            "@llvm\ndef mod(x:Int)(y:{v:Int | v!=0}):Int:=x%y; def main(u:Int):Unit:=let p:=print (mod (0-7) 3) in print (mod 7 (0-3));",
            "2\n-2\n",
        ),
        (
            "bool",
            "@llvm\ndef negative(x:Int):Bool:=x<0; def main(u:Int):Unit:=let p:=print (negative (0-1)) in print (negative 3);",
            "True\nFalse\n",
        ),
        ("bool-not", "@llvm\ndef neg(b:Bool):Bool:=!b; def main(u:Int):Unit:=print (neg true);", "False\n"),
        (
            "float",
            "@llvm\ndef inc(x:Float):Float:=x + 0.1; def main(u:Int):Unit:=print (inc 0.2);",
            "0.30000001192092896\n",
        ),
        (
            "float-compare",
            "@llvm\ndef smaller(x:Float)(y:Float):Bool:=x < y; def main(u:Int):Unit:=print (smaller 0.1 0.2);",
            "True\n",
        ),
        ("constant", "@llvm\ndef result:Int:=42; def main(u:Int):Unit:=print result;", "42\n"),
        (
            "call",
            "@llvm\ndef f(x:Int):Int:=x+1; @llvm\ndef g(x:Int):Int:=f (x*2); def main(u:Int):Unit:=print (g 10);",
            "21\n",
        ),
        (
            "recursive",
            "@llvm\ndef sum(n:{v:Int | v>=0}):Int:=if n=0 then 0 else n+(sum (n-1)); def main(u:Int):Unit:=print (sum 10);",
            "55\n",
        ),
        (
            "partial",
            "@llvm\ndef add(x:Int)(y:Int):Int:=x+y; def main(u:Int):Unit:=let f:=add 30 in print (f 12);",
            "42\n",
        ),
        (
            "call-width",
            "@llvm\ndef id(x:Int):Int:=x; @llvm\ndef f(x:Int):Int:=id (x+1)/2; def main(u:Int):Unit:=print (f 2147483647);",
            "-1073741824\n",
        ),
        ("import", "import Counter; def main(u:Int):Unit:=print (Counter.inc 41);", "42\n"),
        (
            "guarded-half",
            "@llvm\ndef halve(x:{v:Int | v>=0}):Int:=x/2; def main(u:Int):Unit:=print (halve 2147483647);",
            "1073741823\n",
        ),
        (
            "bounded-refinement",
            "@llvm\ndef f(x:{v:Int | v>=0 && v<100}):Int:=((x+1):{v:Int | v>0}); def main(u:Int):Unit:=print (f 99);",
            "100\n",
        ),
        (
            "overflow-refinement",
            "@llvm\ndef f(x:{v:Int | v>=0}):Int:=((x+1):{v:Int | v>0}); def main(u:Int):Unit:=print (f 2147483647);",
            "-2147483648\n",
        ),
        (
            "typed-local",
            "@llvm\ndef f(x:{v:Int | v>=0}):Int:=let y:{v:Int | v>=0}:=x in y/2; def main(u:Int):Unit:=print (f 17);",
            "8\n",
        ),
        (
            "typed-local-wide",
            "@llvm\ndef f(x:{v:Int | v>=0}):Int:=let y:{v:Int | v>0}:=x+1 in y/2; def main(u:Int):Unit:=print (f 2147483647);",
            "1073741824\n",
        ),
        (
            "fresh-call-range",
            "@llvm\ndef f(x:Int):{r:Int | r>=0 && r<=1}:=if x>0 then 1 else 0; @llvm\ndef g(x:Int):Int:=(f x)/2; def main(u:Int):Unit:=print (g 17);",
            "0\n",
        ),
        (
            "branch-scope",
            "@llvm\ndef f(x:Int):Int:=if x>=0 then ((x):{v:Int | v>=0}) else x; def main(u:Int):Unit:=print (f (0-17));",
            "-17\n",
        ),
        (
            "array-store-return",
            "open Array\n@llvm\ndef change(1 arr:{r:(Array Int)|size r>1}):{r:(Array Int)|size r=size arr}:=Array.set arr 1 42; "
            "def main(u:Int):Unit:=let 1 a:=change #[1,2,3] in print (Array.take a 1);",
            "42\n",
        ),
        (
            "array-reduce",
            "open Array\nopen ArrayKernels\n@llvm\ndef add(acc:Int)(curr:Int):Int:=acc+curr; "
            "@llvm\ndef sum_n(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):Int:=reduce_n_int add 0 arr n; "
            "def main(u:Int):Unit:=print (sum_n #[1,2,3,4] 4);",
            "10\n",
        ),
        (
            "array-count",
            "open Array\nopen ArrayKernels\n@llvm\ndef pred(x:Int):Bool:=x>10; "
            "@llvm\ndef c(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):Int:=count_n_int pred arr n; "
            "def main(u:Int):Unit:=print (c #[5,15,8,25,3] 5);",
            "2\n",
        ),
        (
            "allocated-map",
            "open Array\nopen ArrayKernels\n@llvm\ndef inc(x:Int):Int:=x+1; "
            "@llvm\ndef mapped(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):"
            "{r:(Array Int)|size r=n}:=map_n_int inc arr n; "
            "def main(u:Int):Unit:=let 1 a:=mapped #[1,2,3] 3 in print (Array.take a 1);",
            "3\n",
        ),
        (
            "allocated-zip",
            "open Array\nopen ArrayKernels\n@llvm\ndef sub(x:Int)(y:Int):Int:=x-y; "
            "@llvm\ndef zipped(1 xs:(Array Int))(1 ys:{r:(Array Int)|size r=size xs})(n:{k:Int|k=size xs}):"
            "{r:(Array Int)|size r=n}:=zipWith_n_int sub xs ys n; "
            "def main(u:Int):Unit:=let 1 a:=zipped #[1,2,3] #[10,20,30] 3 in print (Array.take a 1);",
            "-18\n",
        ),
        (
            "selected-filter",
            "open Array\nopen ArrayKernels\n@llvm\ndef pos(x:Int):Bool:=x>0; "
            "@llvm\ndef filtered(1 arr:(Array Int))(n:{k:Int|k=size arr}):(Array Int):=filter_n_int pos arr n; "
            "def main(u:Int):Unit:=let 1 a:=filtered #[-1,2,3,-4] 4 in let x:=sum a in let _:=Array.dispose a in print x;",
            "5\n",
        ),
        (
            "ndarray-original-matrix",
            (REPO / "examples/llvm/gpu/zero_matrix_2d.ae").read_text().replace("@gpu", "@llvm"),
            "0\n",
        ),
        (
            "ndarray-original-volume",
            (REPO / "examples/llvm/gpu/zero_volume_3d.ae").read_text().replace("@gpu", "@llvm"),
            "0.0\n",
        ),
        (
            "ndarray-row-callback",
            "open Array\nopen NDArray\n"
            "@llvm\ndef rows_it(1 m:(NDArray Int Rank2))(salt:Int):(NDArray Int Rank2):="
            "map_rows m (fun i => fun row => fill row (i+salt)); "
            "def main(u:Int):Unit:=let 1 a:=to_array (to_1d (rows_it (full2 3 2 0) 1)) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "12\n",
        ),
        (
            "ndarray-original-reduction",
            (REPO / "examples/llvm/gpu/reductions.ae").read_text().replace("@gpu", "@llvm"),
            "524800\n0\n1024\n",
        ),
        (
            "ndarray-original-filter-reduction",
            (REPO / "examples/llvm/gpu/filter.ae").read_text().replace("@gpu", "@llvm"),
            "262656\n",
        ),
        (
            "ndarray-direct-map",
            "open Array\nopen NDArray\n"
            "@llvm\ndef map_it(1 a:(NDArray Int Rank2))(bias:Int):(NDArray Int Rank2):=NDArray.map a (fun x => x+bias); "
            "def main(u:Int):Unit:=let 1 a:=to_array (to_1d (map_it (full2 2 3 7) 5)) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "72\n",
        ),
        (
            "ndarray-direct-zip",
            "open Array\nopen NDArray\n"
            "@llvm\ndef zip_it(1 a:{r:(NDArray Int Rank2)|r.ndim=2 && r.dimension_size 0=2 && r.dimension_size 1=3})"
            "(1 b:{r:(NDArray Int Rank2)|r.ndim=2 && r.dimension_size 0=2 && r.dimension_size 1=3}):(NDArray Int Rank2):="
            "NDArray.zipWith a b (fun x => fun y => x-y); "
            "def main(u:Int):Unit:=let 1 a:=to_array (to_1d (zip_it (full2 2 3 7) (full2 2 3 2))) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "30\n",
        ),
        (
            "ndarray-inclusive-prefix",
            "open Array\nopen NDArray\n"
            "@llvm\ndef prefix(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):=NDArray.scan a (fun x => fun y => x+y) 10; "
            "def main(u:Int):Unit:=let 1 a:=to_array (prefix (from_array #[1,2,3,4])) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "60\n",
        ),
        (
            "ndarray-exclusive-prefix",
            "open Array\nopen NDArray\n"
            "@llvm\ndef prefix(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):=NDArray.scan_exclusive a (fun x => fun y => x+y) 10; "
            "def main(u:Int):Unit:=let 1 a:=to_array (prefix (from_array #[1,2,3,4])) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "50\n",
        ),
        (
            "ndarray-axis-fold",
            "open Array\nopen NDArray\n"
            "@llvm\ndef axis_fold(1 a:{r:(NDArray Int Rank2)|r.ndim=2}):(NDArray Int Rank2):=NDArray.reduce_axis a 1 (fun x => fun y => x+y) 10; "
            "def main(u:Int):Unit:=let 1 a:=to_array (to_1d (axis_fold (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3))) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "41\n",
        ),
        (
            "ndarray-fused-wrap",
            "open Array\nopen NDArray\n"
            "@llvm\ndef fused(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):="
            "NDArray.map (NDArray.map a (fun x => x+2147483647)) (fun x => if x<0 then 99 else 48); "
            "def main(u:Int):Unit:=let 1 a:=to_array (fused (from_array #[4,1,6,2])) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "396\n",
        ),
        (
            "ndarray-fused-float-round",
            "open Array\nopen NDArray\n"
            "@llvm\ndef fused(1 a:(NDArray Float Rank1)):(NDArray Float Rank1):="
            "NDArray.map (NDArray.map a (fun x => x + 1.0)) (fun x => x - 16777216.0); "
            "def main(u:Int):Unit:=let 1 m:=fused (full1 4 16777216.0) in "
            "let n:=NDArray.reduce m (fun x => fun y => x + y) 0.0 in let _:=discard m in print n;",
            "0.0\n",
        ),
        (
            "ndarray-scheduled-filter",
            "open Array\nopen NDArray\n"
            "@llvm\ndef scheduled(1 a:(NDArray Int Rank2))(cutoff:Int):(NDArray Int Rank1):="
            "let 1 b:=NDArray.scan (NDArray.map a (fun x => x+3)) (fun x => fun y => x+y) (6+1) "
            "in NDArray.filter b (fun x => x>cutoff); "
            "def main(u:Int):Unit:=let 1 a:=to_array (scheduled (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3) 16) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "134\n",
        ),
        (
            "ndarray-scheduled-type-change",
            "open Array\nopen NDArray\n"
            "@llvm\ndef scheduled(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):="
            "let 1 b:=NDArray.map a (fun x => x>2) in let 1 c:=NDArray.scan b (fun x => fun y => x||y) false "
            "in NDArray.map c (fun x => if x then 1 else 0); "
            "def main(u:Int):Unit:=let 1 a:=to_array (scheduled (from_array #[1,2,3,4])) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "2\n",
        ),
        (
            "ndarray-scheduled-fused-width",
            "open Array\nopen NDArray\n"
            "@llvm\ndef normalized(1 a:(NDArray Float Rank1)):(NDArray Float Rank1):="
            "NDArray.scan (NDArray.map (NDArray.map a (fun x => x + 1.0)) "
            "(fun x => x - 16777216.0)) (fun x => fun y => x + y) 0.0; "
            "def main(u:Int):Unit:=let 1 m:=normalized (full1 4 16777216.0) in "
            "let n:=NDArray.reduce m (fun x => fun y => x + y) 0.0 in let _:=discard m in print n;",
            "0.0\n",
        ),
        (
            "ndarray-scheduled-reordered-lets",
            "open Array\nopen NDArray\n"
            "@llvm\ndef normalized(1 a:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4})"
            "(1 b:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4}):(NDArray Int Rank1):="
            "let 1 left:=NDArray.scan a (fun x => fun y => x+y) 1 in "
            "let 1 right:=NDArray.scan b (fun x => fun y => x+y) 1 in "
            "NDArray.zipWith right left (fun x => fun y => x-y); "
            "def main(u:Int):Unit:=let 1 a:=to_array (normalized (full1 4 2) (full1 4 3)) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "10\n",
        ),
        (
            "ndarray-scheduled-conditional-fused",
            "open Array\nopen NDArray\n"
            "@llvm\ndef conditional(1 a:(NDArray Int Rank1))(gate:Bool):(NDArray Int Rank1):="
            "NDArray.scan (if gate then let 1 b:=NDArray.map a (fun x => x+1) in "
            "NDArray.map b (fun x => x*2) else a) (fun x => fun y => x+y) 0; "
            "def main(u:Int):Unit:=let 1 a:=to_array (conditional (from_array #[1,2,3,4]) true) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "60\n",
        ),
        (
            "ndarray-scheduled-conditional-skip",
            "open Array\nopen NDArray\n"
            "@llvm\ndef conditional(1 a:(NDArray Int Rank1))(gate:Bool)(bias:Int):(NDArray Int Rank1):="
            "NDArray.map (if gate then (if bias>0 then NDArray.scan a (fun x => fun y => x+y) 1 else a) "
            "else NDArray.map a (fun x => x-1)) (fun x => x+10); "
            "def main(u:Int):Unit:=let 1 a:=to_array (conditional (from_array #[1,2,3,4]) false 1) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "46\n",
        ),
        (
            "ndarray-selected-helper",
            "open Array\nopen NDArray\n"
            "@llvm\ndef helper(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):=NDArray.map a (fun x => x+bias); "
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):=NDArray.map (helper a bias) (fun x => x*2); "
            "def main(u:Int):Unit:=let 1 a:=to_array (run (from_array #[1,2,3,4]) 7) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "76\n",
        ),
        (
            "ndarray-computed-helper",
            "open Array\nopen NDArray\n"
            "@llvm\ndef helper(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):=NDArray.map a (fun x => x+bias/2); "
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):=helper a (bias+1); "
            "def main(u:Int):Unit:=let 1 a:=to_array (run (from_array #[1]) 2147483647) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "1073741825\n",
        ),
        (
            "ndarray-local-helper",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):= "
            "let helper : (1 arr:(NDArray Int Rank1)) -> (NDArray Int Rank1) := "
            "fun arr => NDArray.map arr (fun x => x+bias) in NDArray.map (helper a) (fun x => x*2); "
            "def main(u:Int):Unit:=let 1 a:=to_array (run (from_array #[1,2,3,4]) 7) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "76\n",
        ),
        (
            "ndarray-shared-scalar",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):= "
            "let seed:=bias+1 in NDArray.map a (fun x => x+seed/2); "
            "def main(u:Int):Unit:=let 1 a:=to_array (run (from_array #[1]) 2147483647) "
            "in let total:=sum a in let _:=Array.dispose a in print total;",
            "-1073741823\n",
        ),
        (
            "ndarray-scalar-reduction",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):Int:="
            "let 1 b:=NDArray.map a (fun x => x+bias) in "
            "let n:=NDArray.reduce b (fun acc => fun x => acc+x) 0 in let _:=discard b in n; "
            "def main(u:Int):Unit:=print (run (from_array #[1,2,3,4]) 7);",
            "38\n",
        ),
        (
            "ndarray-terminal-unit",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1)):Unit:=discard (NDArray.map a (fun x => x+3)); "
            "def main(u:Int):Unit:=let _:=run (from_array #[1,2,3,4]) in print 42;",
            "42\n",
        ),
        (
            "ndarray-terminal-literal",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1)):Int:="
            "let _:=discard (NDArray.map a (fun x => x)) in 2147483648; "
            "def main(u:Int):Unit:=print (run (from_array #[1,2,3,4]));",
            "2147483648\n",
        ),
        (
            "ndarray-scalar-composition",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):Int:="
            "(bias+1)/2 + (NDArray.reduce (NDArray.map a (fun x => x+3)) (fun acc => fun x => acc+x) 0); "
            "def main(u:Int):Unit:=print (run (from_array #[1,2,3,4]) 2147483647);",
            "1073741846\n",
        ),
        (
            "ndarray-collective-condition",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):Int:="
            "if (NDArray.reduce (NDArray.map a (fun x => x+3)) (fun acc => fun x => acc+x) 0)>bias "
            "then 2147483648 else 7; "
            "def main(u:Int):Unit:=print (run (from_array #[1,2,3,4]) 7);",
            "2147483648\n",
        ),
        (
            "ndarray-anonymous-fused",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):="
            "NDArray.map (((fun arr => NDArray.map arr (fun x => x+bias)) : (1 arr:(NDArray Int Rank1)) -> (NDArray Int Rank1)) a) (fun x => x*2); "
            "def main(u:Int):Unit:=let 1 a:=to_array (run (from_array #[1,2,3,4]) 7) in let n:=sum a in let _:=Array.dispose a in print n;",
            "76\n",
        ),
        (
            "ndarray-local-scalar-helper",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1))(bias:Int):Int:="
            "let helper : (1 arr:(NDArray Int Rank1)) -> Int := fun arr => NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0 in helper a+bias; "
            "def main(u:Int):Unit:=print (run (from_array #[1,2,3,4]) 7);",
            "45\n",
        ),
        (
            "ndarray-anonymous-unit",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(1 a:(NDArray Int Rank1)):Unit:="
            "((fun arr => discard (NDArray.map arr (fun x => x+3))) : (1 arr:(NDArray Int Rank1)) -> Unit) a; "
            "def main(u:Int):Unit:=let _:=run (from_array #[1,2,3,4]) in print 42;",
            "42\n",
        ),
        (
            "ordinary-anonymous-scalar",
            "@llvm\ndef run(bias:Int):Int:=((fun n => n/2) : (n:Int) -> Int) (bias+1); "
            "def main(u:Int):Unit:=print (run 2147483647);",
            "-1073741824\n",
        ),
        (
            "ordinary-named-borrowed-reduce",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(borrow a:(NDArray Int Rank1))(bias:Int):Int:="
            "let helper : (borrow arr:(NDArray Int Rank1)) -> (n:Int) -> Int := "
            "fun arr => fun n => NDArray.reduce arr (fun acc => fun x => acc+x+n/2) 0 in helper a (bias+1); "
            "def main(u:Int):Unit:=let 1 a:=from_array #[1,2,3] in let n:=run a 2147483647 in let _:=discard a in print n;",
            "1073741830\n",
        ),
        (
            "ordinary-anonymous-borrowed-reduce",
            "open Array\nopen NDArray\n"
            "@llvm\ndef run(borrow a:(NDArray Int Rank1))(bias:Int):Int:="
            "((fun n => fun arr => NDArray.reduce arr (fun acc => fun x => acc+x+n/2) 0) : (n:Int) -> (borrow arr:(NDArray Int Rank1)) -> Int) (bias+1) a; "
            "def main(u:Int):Unit:=let 1 a:=from_array #[1,2,3] in let n:=run a 2147483647 in let _:=discard a in print n;",
            "1073741830\n",
        ),
        (
            "fold-output",
            "def effect:{v:Unit | print 7=unit}:=unit; @llvm\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f 7);",
            "7\n8\n",
        ),
    ]


def verify(binary, native_only=False):
    with tempfile.TemporaryDirectory(prefix="aeon-native-llvm-installed-") as root:
        base = Path(root)
        executable = base / "prefix/bin/aeon-native"
        executable.parent.mkdir(parents=True)
        shutil.copy2(binary, executable)
        shutil.copytree(
            REPO / "aeon/libraries",
            base / "prefix/share/aeon/libraries",
            ignore=shutil.ignore_patterns("*.aec", "__pycache__"),
        )
        project = base / "project"
        project.mkdir()
        (project / "Counter.ae").write_text("@llvm\ndef inc(n:Int):Int:=n+1;")
        common = dict(os.environ)
        common.pop("AEONPATH", None)
        common.pop("AEON_NATIVE_LIBRARIES", None)
        native_env = {**common, "PATH": "/nonexistent"}

        def run(path, flags=(), source=False, unavailable=False):
            env = common if source else native_env
            if unavailable:
                env = {**env, "AEON_NATIVE_LLVM_LIBRARY": str(base / "absent/libLLVM.so")}
            cmd = [sys.executable, "-m", "aeon"] if source else [str(executable)]
            proc = subprocess.run(
                [*cmd, str(path), *flags], cwd=project, env=env, capture_output=True, encoding="utf-8", timeout=120
            )
            return proc.returncode, proc.stdout, proc.stderr

        def file(name, src):
            path = project / f"{name}.ae"
            path.write_text(src)
            return path

        counts = {"exact": 0, "contract": 0, "unsupported": 0, "resource_guard": 0, "library_guard": 0}
        for name, src, out in cases():
            p = file(name, src)
            actual = run(p)
            assert actual == (0, out, ""), (name, actual)
            if not native_only:
                ref = run(p, source=True)
                assert actual == ref, (name, actual, ref)
            counts["exact"] += 1
            print("LLVM exact:", name, flush=True)

        # Real caller blame before the first compiled symbol invocation.
        p = file(
            "contract",
            '@llvm\ndef positive(x:{v:Int | v>0}):Int:=x; def main(u:Int):Unit:=print (positive (native "-1"));',
        )
        actual = run(p, ("--runtime-verification",))
        assert actual[0] == 16 and "Contract violation (blame: caller): binding 'positive'" in actual[1], actual
        if not native_only:
            ref = run(p, ("--runtime-verification",), source=True)
            assert (actual[0], alpha_diagnostic(actual[1]), actual[2]) == (ref[0], alpha_diagnostic(ref[1]), ref[2]), (
                actual,
                ref,
            )
        counts["contract"] += 1

        # No LLVM library / no interpreter fallback. Ordinary interpreter and
        # --check do not load LLVM even if a configured path is unavailable.
        p = project / "wrap.ae"
        actual = run(p, unavailable=True)
        assert (
            actual[:2] == (16, "")
            and "LLVM 19 shared library not found" in actual[2]
            and "no interpreter fallback" in actual[2]
        ), actual
        assert run(p, ("--check",), unavailable=True) == (0, "", "")
        ordinary = file("ordinary", "def inc(x:Int):Int:=x+1; def main(u:Int):Unit:=print (inc 2147483647);")
        assert run(ordinary, unavailable=True) == (0, "2147483648\n", "")
        counts["library_guard"] += 3

        for name, src in [
            (
                "unsupported-array",
                "import Array; @llvm\ndef f(borrow arr:(Array Int)):Int:=Array.length arr; def main(u:Int):Int:=0;",
            ),
            ("unsupported-foreign", '@llvm\ndef f(x:Int):Int:=native "x+1"; def main(u:Int):Int:=f u;'),
            ("unsupported-gpu", "@gpu\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f u);"),
        ]:
            p = file(name, src)
            actual = run(p)
            assert actual[:2] == (16, "") and "no interpreter fallback" in actual[2], (name, actual)
            assert run(p, ("--check",)) == (0, "", ""), name
            if not native_only:
                assert run(p, ("--check",), source=True) == (0, "", ""), name
            counts["unsupported"] += 1

        # The checked source permits trusted native values and deep
        # verified recursion. Source is only checked for these guard cases.
        # The generated machine code uses real guards for the dangerous
        # divisor / depth and returns explicit failure, not fake execution.
        for name, src, code, category, out in [
            (
                "division-zero",
                '@llvm\ndef safe(x:{v:Int | v!=0}):Int:=10/x; def main(u:Int):Unit:=let p:=print 9 in print (safe (native "0"));',
                1,
                "ZeroDivisionError",
                "9\n",
            ),
            (
                "division-overflow",
                "@llvm\ndef f(x:Int):Int:=let t:=x*x in let z:=t*(0-2) in z/(0-1); def main(u:Int):Unit:=print (f (0-2147483648));",
                1,
                "OverflowError",
                "",
            ),
            (
                "recursion-limit",
                "@llvm\ndef deep(n:{v:Int | v>=0}):Int:=if n=0 then 0 else deep (n-1); def main(u:Int):Unit:=print (deep 1000);",
                16,
                "ResourceLimit",
                "",
            ),
        ]:
            p = file(name, src)
            actual = run(p)
            assert actual[:2] == (code, out) and category in actual[2], (name, actual)
            assert run(p, ("--check",)) == (0, "", ""), name
            if not native_only:
                assert run(p, ("--check",), source=True) == (0, "", ""), name
            counts["resource_guard"] += 1

        print(f"Native installed LLVM scalar/Array CLI: {counts}; zero mismatches in stated comparison/gate contract")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--binary", required=True, type=Path)
    p.add_argument("--native-only", action="store_true")
    args = p.parse_args()
    verify(args.binary, args.native_only)
