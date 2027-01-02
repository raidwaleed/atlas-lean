# Uniqueness on the conjugate diagonal

Let $V\subseteq\mathbb C^n\times\mathbb C^n$ be a connected open set that meets the conjugate diagonal

$$D=\{(z,\bar z):z\in\mathbb C^n\},$$

where conjugation acts coordinatewise. If two holomorphic functions $F,G:V\to\mathbb C$ agree at every point of $V\cap D$, then they agree throughout $V$.

For $n\ge1$ the set $V\cap D$ contains no nonempty open subset of $\mathbb C^n\times\mathbb C^n$.

## Depends on

- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic means complex differentiable jointly in the two blocks of variables.
- [Connected sets](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)

## Proof depends on

- [Wirtinger derivatives of the trace on the conjugate diagonal](../../../../../Analysis/complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/wirtinger-derivatives-of-the-trace-on-the-conjugate-diagonal.md): the mixed Wirtinger derivatives of $z\mapsto(F-G)(z,\bar z)$ are the values on $V\cap D$ of the holomorphic partial derivatives of $F-G$, so all of these vanish there.
- [Bar Deriv Along](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md) and [Chain rule for Jacobian matrices](../../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the identities for the mixed derivatives come from the chain rule for the real-coordinate map $z\mapsto(z,\bar z)$, applied repeatedly, with Wirtinger derivatives in each coordinate direction.
- [Holomorphic maps of several complex variables are analytic](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md) and [Eventually Eq zero of taylor Coeff eq zero](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-eq-zero-of-taylor-coeff-eq-ze.md): translate a point of $V\cap D$ to the origin; all Taylor coefficients of $F-G$ vanish there, so $F-G$ vanishes near this point.
- [Identity theorem for holomorphic maps](../identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): it carries the agreement on a nonempty open subset of $V$ to all of $V$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=106), v4.5 (December 9, 2026), §3.1, Lemma 3.1.4 and proof, pp. 106–107; §1.2, Proposition 1.2.2, pp. 22–23 (Taylor coefficients), and Theorem 1.2.7, p. 25 (identity theorem).
