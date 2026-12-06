# Single-modality weights

For normalized weights `w` that vanish off modality `m`, the
`w`-weighted affinity from cell `i` to `j` is the `m`-affinity, and, provided `i` has at least
`k + 1` candidates, the top-`(k + 1)` choices among those candidates by that score are exactly
the `(k + 1)`-subsets of the candidates whose members are no farther from `i` in modality `m`
than any unselected candidate. Derived here, not stated in the source.
