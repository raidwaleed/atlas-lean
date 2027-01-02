# Le div Pow2 Round Even of le

A numerator strictly above the halfway point between `(c - 1) * 2^k` and `c * 2^k`, that is
`2 * c * 2 ^ k < 2 * a + 2 ^ k`, rounds to at least `c`. A numerator at least `c * 2^k` is the
special case. At the halfway point itself the bound can fail: `c = 1`, `k = 1`, `a = 1` is a tie
with even quotient `0` and rounds to `0`.
