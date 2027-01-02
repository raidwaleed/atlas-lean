# Generation Mean

Discounted generation measures, starting with `δ_(s,0)` and translating each child's
relative birth time by its parent's birth time. For a measurable `b` and a Markov
kernel `γ` of child types, on measurable rectangles this is exactly
`μ_λ^(n+1)(s,A×B) = ∫ μ_λ(r,A×(B-u)) μ_λ^n(s,dr×du)`.
