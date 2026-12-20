# Centred weight-consistent weights

**Centred weight-consistent weights** (Ramos-Onsins et al. 2023, Eq. (9)): from a weight
function `W` of the frequency `f ∈ (0, 1)`, the weights
`W_i^{(n)} = W(i / n) - (n - 1)⁻¹ ∑_{j=1}^{n-1} W(j / n)`: the values of `W` at the sample
frequencies `i / n`, minus their mean, so that they sum to `0` (`sum_centredWeights`). It is
meaningful for `n ≥ 2`. When `W` has bounded variation on `[0, 1]` and `∫₀¹ W = 0`, the
correction is `O(1 / n)`, so that `W_i^{(n)} ≃ W(i / n)` (`exists_abs_centredWeights_sub_le`).
