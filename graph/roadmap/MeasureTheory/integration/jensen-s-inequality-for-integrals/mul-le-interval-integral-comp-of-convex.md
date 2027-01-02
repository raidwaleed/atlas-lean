# Jensen's inequality for a convex function of a path in `(0, b]`

Let `f` be convex on
`(0, b]`, let `T ≥ 0`, and let `R t ∈ (0, b]` for every `t ∈ (0, T)`. If `R` and `f ∘ R` are
interval integrable on `[0, T]`, then
`T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t)`.

`f` need not be antitone, `T = 0` is allowed (both sides vanish), and `R` is constrained only on
the open interval `(0, T)`. The source's statement, for `f` convex and antitone, `T > 0` and
`R t ∈ (0, b]` on `[0, T]`, is a special case.

## Sources

- F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, proof of Proposition 1 (Jensen's inequality for the time average of a convex function of the effective reproduction number).
