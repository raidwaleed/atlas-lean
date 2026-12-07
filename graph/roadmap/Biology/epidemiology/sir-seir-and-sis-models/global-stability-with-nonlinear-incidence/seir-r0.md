# Basic reproduction number of the SEIR model

`R₀ = h(1) g'(0) / (B (δ + μ))` for the SEIR model, with `B = (θ + μ) / θ`, where `g'(0)` is the
right slope of `g` at `0` (`slopeAtZero g`) and a quotient by `0` is read as `0`.

The source's version: `R₀ = θ ∂f(S₀, I₀, N)/∂I / ((θ + μ) (δ + μ))` (3.7), which for the incidence
`f = h(S) g(I)` at the infection-free state `S₀ = N = 1`, `I₀ = 0` is `h(1) g'(0) / (B (δ + μ))`.

## Sources

- Korobeinikov and Maini (2005), Math. Med. Biol. 22, 113–128 (the published version, read in the
  Oxford Research Archive's open copy): Eq. (3.7), p. 120, and Section 4, p. 122
  (`B = (θ + μ) / θ`).
