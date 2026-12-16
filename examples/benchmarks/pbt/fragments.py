"""Bottom-up inference for the policy expression fragment."""


def infer(t):
    match t:
        case ("Syntax_number", _) | ("Syntax_principal",) | ("Syntax_owner",):
            return int
        case ("Syntax_yes",) | ("Syntax_no",):
            return bool
        case ("Syntax_plus", a, b) if infer(a) is infer(b) is int:
            return int
        case ("Syntax_equal", a, b) if infer(a) is infer(b) and infer(a) is not None:
            return bool
        case ("Syntax_both", a, b) if infer(a) is infer(b) is bool:
            return bool
        case ("Syntax_neg", a) if infer(a) is bool:
            return bool
    return None
