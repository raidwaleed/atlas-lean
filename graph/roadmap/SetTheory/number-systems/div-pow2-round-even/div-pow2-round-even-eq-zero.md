# Div Pow2 Round Even eq zero

A numerator at most half the divisor, that is `2 * n ≤ 2 ^ k`, rounds to zero: at the tie
`2 * n = 2 ^ k` the even quotient `0` is chosen. A numerator strictly below half the divisor with
`k` positive is the special case; for `k = 0` the hypothesis forces `n = 0`. Just above half the
divisor the result fails: `k = 2`, `n = 3` rounds to `1`.
