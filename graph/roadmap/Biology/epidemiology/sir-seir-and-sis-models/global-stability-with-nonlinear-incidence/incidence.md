# Adapted incidence hypotheses

An adaptation of conditions (2.1)–(2.3), not those
conditions: `h` and `g` are `C¹` on `[0, ∞)`, vanish at `0` and are strictly increasing on
`[0, ∞)`, and `g` is concave on `[0, ∞)`.

The source's version: conditions (2.1)–(2.3) on the incidence `f(S, I) = h(S) g(I)`, a function
continuous together with its derivatives: `f` vanishes when `S = 0` or `I = 0`, and for all
`S, I > 0` it has positive partial derivatives in `S` and in `I` and satisfies `∂²f/∂I² ≤ 0`;
neither set of conditions implies the other.

The hypotheses here relax those interior conditions, since a
strictly increasing `C¹` function `h` may have a zero derivative at an interior point and
concavity of `g` needs no second derivative. They add regularity at the boundary: `h` and `g` are
`C¹` up to `0`, so the right slope `g'(0)` in `R₀` is a real number, whereas (2.1)–(2.3) allow
`g(I) = √I`, whose slope at `0` is infinite (the source keeps a finite slope at `0` as the
separate assumption (2.4)). The hypotheses still give what the proof of Theorem 4.1 uses: `h` and
`g` are positive on `(0, ∞)`, so the Lyapunov functions are defined; `h(S) - h(S*)` has the sign
of `S - S*`; `g(I) / I` is nonincreasing on `(0, ∞)`, which gives (4.5) and `g(I) ≤ g'(0) I`;
the partial derivatives `∂V/∂S = 1 - h(S*) / h(S)` and `∂V/∂I = B (1 - g(I*) / g(I))` of the
Lyapunov function (4.4) increase strictly, so `Q*` is its only extremum; and, with `μ > 0` and
`δ ≥ 0` in the SIR and SEIR models and `θ > 0` in the SEIR model, the equilibrium equations (4.3)
have exactly one solution with `S* ≥ 0` and `I* > 0` when `R₀ > 1` and none when `R₀ ≤ 1`.

## Sources

- Korobeinikov and Maini (2005), Math. Med. Biol. 22, 113–128 (the published version, read in the
  Oxford Research Archive's open copy): Section 2, conditions (2.1)–(2.3), p. 114, and
  (2.4), p. 115; Eqs. (4.3)–(4.5), pp. 122–124; and Theorem 4.1, p. 123.
