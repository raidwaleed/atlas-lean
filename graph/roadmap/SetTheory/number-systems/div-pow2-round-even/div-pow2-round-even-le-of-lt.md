# Div Pow2 Round Even le of lt

A numerator strictly below the halfway point between `c * 2^k` and `(c + 1) * 2^k`, that is
`2 * a < (2 * c + 1) * 2 ^ k`, rounds to at most `c`. A numerator strictly below `c * 2^k` is the
special case. At the halfway point itself the bound can fail: `a = 3`, `k = 1`, `c = 1` is a tie
with odd quotient and rounds to `2`.
