import copy

# ------------------------------
#  Utility Functions
# ------------------------------

def is_variable(x):
    return isinstance(x, str) and x[0].islower()

def substitute(theta, x):
    """Apply substitution θ to an expression"""
    if isinstance(x, list):
        return [substitute(theta, xi) for xi in x]
    if isinstance(x, tuple):
        return tuple(substitute(theta, list(x)))
    if is_variable(x) and x in theta:
        return theta[x]
    return x

# ------------------------------
#  Unification
# ------------------------------

def unify(x, y, theta=None):
    """Unify two expressions and return substitution θ"""
    if theta is None:
        theta = {}

    # apply θ
    x = substitute(theta, x)
    y = substitute(theta, y)

    if x == y:
        return theta

    if is_variable(x):
        return unify_var(x, y, theta)

    if is_variable(y):
        return unify_var(y, x, theta)

    if isinstance(x, tuple) and isinstance(y, tuple) and len(x) == len(y):
        for a, b in zip(x, y):
            theta = unify(a, b, theta)
            if theta is None:
                return None
        return theta

    return None

def unify_var(var, x, theta):
    if var in theta:
        return unify(theta[var], x, theta)
    if is_variable(x) and x in theta:
        return unify(var, theta[x], theta)
    if occurs_check(var, x, theta):
        return None
    theta_new = theta.copy()
    theta_new[var] = x
    return theta_new

def occurs_check(var, x, theta):
    """Check if var occurs in x to prevent infinite substitution"""
    if var == x:
        return True
    if isinstance(x, tuple) or isinstance(x, list):
        return any(occurs_check(var, xi, theta) for xi in x)
    if is_variable(x) and x in theta:
        return occurs_check(var, theta[x], theta)
    return False

# ------------------------------
#  Forward Chaining (FOL-FC-ASK)
# ------------------------------

def fol_fc_ask(KB, query):
    """
    KB: list of clauses
    query: atomic sentence tuple e.g. ('Parent', 'John', 'x')
    """
    facts = set()
    rules = []

    # Separate rules and facts
    for clause in KB:
        if clause["type"] == "fact":
            facts.add(tuple(clause["head"]))
        else:
            rules.append(clause)

    new = set()

    while True:
        new = set()

        for rule in rules:
            premises = rule["body"]
            head = tuple(rule["head"])

            # find substitution θ for all premises
            thetas = [{}]

            for premise in premises:
                updated_thetas = []
                for theta in thetas:
                    p_inst = substitute(theta, premise)
                    for fact in facts:
                        # Try unify
                        u = unify(tuple(p_inst), fact, theta.copy())
                        if u is not None:
                            updated_thetas.append(u)
                thetas = updated_thetas

            # apply substitutions to head
            for theta in thetas:
                h = substitute(theta, head)

                h_tuple = tuple(h)
                if h_tuple not in facts:
                    new.add(h_tuple)

                # check if unifies with query
                phi = unify(h_tuple, query, {})
                if phi is not None:
                    return phi  # success

        if not new:
            return False

        facts.update(new)

# ------------------------------
# Example Usage
# ------------------------------

if __name__ == "__main__":

    # KB FORMAT:
    # Fact = {"type": "fact", "head": ('Predicate', arg1, arg2, ...)}
    # Rule = {"type": "rule", "body": [('P1',...),('P2',...)], "head": ('Q',...)}

    KB = [

        # FACTS
        {"type": "fact", "head": ("Parent", "john", "mary")},
        {"type": "fact", "head": ("Parent", "mary", "alice")},

        # RULE: Parent(x,y) ∧ Parent(y,z) ⇒ Grandparent(x,z)
        {
            "type": "rule",
            "body": [
                ("Parent", "x", "y"),
                ("Parent", "y", "z")
            ],
            "head": ("Grandparent", "x", "z")
        }
    ]

    query = ("Grandparent", "john", "alice")

    print("Query:", query)
    result = fol_fc_ask(KB, query)

    if result:
        print("\nYES. Substitution =", result)
    else:
        print("\nNO, cannot be proven.")
