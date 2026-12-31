# First-order Taylor remainder bound

Nonlinear first-order propagation has an explicit remainder under
smoothness: if `f` is twice differentiable and
`|f''| ≤ M` everywhere, then the first-order Taylor remainder satisfies
`|f (x₀ + h) - f x₀ - f' x₀ * h| ≤ (M / 2) * h ^ 2`. The second derivative need not be
continuous; the bound for twice continuously differentiable `f` is the special case.
