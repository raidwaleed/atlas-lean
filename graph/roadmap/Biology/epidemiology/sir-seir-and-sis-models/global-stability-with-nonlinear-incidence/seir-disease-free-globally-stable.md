# Korobeinikov–Maini theorem, disease-free case, SEIR

Theorem 4.1(ii) of Korobeinikov and
Maini (2005), under the adapted incidence hypotheses `Incidence` in place of (2.1)–(2.3). With
`μ > 0`, `δ ≥ 0`, `θ > 0` and `R₀ ≤ 1` (the case `R₀ = 1` included), the disease-free
equilibrium `(1, 0, 0)` is the only equilibrium in the closed nonnegative orthant, and it is
Lyapunov stable for and attracts every solution in the closed nonnegative orthant.

## Sources

- A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease models", Math. Med. Biol. 22 (2005) 113–128 (the published version, read in the Oxford Research Archive's open copy): Lemma 3.8 (p. 120), which states for the SEIRS model (3.6), of which (4.2) is the case `α = 0`, `N = 1`, that the infection-free equilibrium is, when `R₀ ≤ 1`, the only nonnegative one and omits the proof, and Theorem 4.1 (p. 123), whose proof of (ii) for the SEIR model (pp. 125–126) computes the derivative of the Lyapunov function `U(S, E, I) = S - h(1) ∫ₐˢ dτ / h(τ) + E + B I`, with `B = (θ + μ) / θ` and `a` a small positive lower limit, along (4.2), bounds it through `g(I) / I ≤ g'(0)` and `R₀ ≤ 1`, and concludes by the asymptotic stability theorem. Derived here: the proof that `(1, 0, 0)` is the only equilibrium in the closed orthant, and the convergence argument, which replaces the asymptotic stability theorem by a dissipation estimate and a lower barrier for `I`, and handles solutions starting at `S = 0`, where `U` need not be defined.
