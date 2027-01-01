"""organum: work on Organum entries locally. `follows` links a Python function to its Lean definition."""

LINKED = []  # filled by `follows`, read by `organum check`


def follows(lean, *, data=(), when=None, tol=1e-9, cases=200, exact=False):
    """Says that a Python function computes what the Lean definition `lean` says.

    The function is unchanged. `organum check` runs both on the same inputs and fails if they differ.

      data    Lean expressions to use as inputs besides the made-up ones, such as "counts.value".
              For a function of several arguments, a tuple of expressions.
      when    which made-up inputs count: a function of the same arguments, returning True or False.
      tol     how far a number may be from Lean's exact answer: tol * max(1, |answer|).
      cases   how many made-up inputs.
      exact   pass fractions.Fraction instead of float.
    """
    if isinstance(data, (str, tuple)) and data:
        data = [data]

    def link(f):
        LINKED.append(
            {
                "lean": lean,
                "f": f,
                "data": list(data),
                "when": when,
                "tol": tol,
                "cases": cases,
                "exact": exact,
            }
        )
        return f

    return link
