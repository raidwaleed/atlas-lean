# A covering map induces isomorphisms on homotopy groups in degrees at least two

Let $p\colon E \to X$ be a covering map: $p$ is continuous, and every point of $X$ has an open neighbourhood $U$ such that $p^{-1}(U)$ is a disjoint union, possibly empty, of open subsets of $E$, each of which $p$ maps homeomorphically onto $U$. Let $e_0 \in E$ and $x_0 = p(e_0)$. Then, for every integer $n \ge 2$, the [induced homomorphism](homotopy-group-induced-homomorphism.md)

$$p_*\colon \pi_n(E, e_0) \to \pi_n(X, x_0), \qquad p_*[\alpha] = [p \circ \alpha],$$

is an isomorphism. No connectedness of $E$ or $X$ is assumed.

## Expansion

Lift a map of the cube $[0,1]^n$ to $X$, starting at $e_0$ above a corner of the cube. The boundary of the cube goes to $x_0$ and is connected, because $n \ge 2$, so its lift stays at $e_0$: this gives surjectivity. A homotopy that keeps the boundary at $x_0$ lifts to a homotopy that keeps the boundary at $e_0$: this gives injectivity. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hatcher's book for the effect of a covering map on the higher homotopy groups, compare the statement with it and give the place.

## Depends on

- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)
- [Functoriality of the positive homotopy groups](homotopy-group-induced-homomorphism.md)

## Proof depends on

- [Is Serre Fibration of is Covering Map](../serre-fibrations/is-serre-fibration-of-is-covering-map.md), for the existence of the lifts
- [Recognizing a path lift](../homotopy-lifting-for-covering-spaces/recognizing-a-path-lift.md), for the uniqueness of the lifts

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (not read; unverified).
