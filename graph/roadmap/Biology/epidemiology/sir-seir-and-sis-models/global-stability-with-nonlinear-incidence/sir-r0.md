# Basic reproduction number of the SIR model

`R₀ = h(1) g'(0) / (δ + μ)` for the SIR model, where `g'(0)` is the right slope of `g` at `0`
(`slopeAtZero g`) and a quotient by `0` is read as `0`.

The source's version: `R₀ = ∂f(S₀, I₀, N)/∂I / (δ + μ)` (3.5), which for the incidence
`f = h(S) g(I)` at the infection-free state `S₀ = N = 1`, `I₀ = 0` is `h(1) g'(0) / (δ + μ)`.

## Sources

- Korobeinikov and Maini (2005), Math. Med. Biol. 22, 113–128 (the published version, read in the
  Oxford Research Archive's open copy): Eq. (3.5), p. 117, and Section 4, p. 122
  (`B = 1`).
