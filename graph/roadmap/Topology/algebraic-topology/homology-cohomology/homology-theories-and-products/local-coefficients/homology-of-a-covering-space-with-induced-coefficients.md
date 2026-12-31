# Homology of a covering space with coefficients induced to the base

Let $p : E \to X$ be a covering map of path-connected spaces and let $\mathcal{L}$ be a local system of abelian groups on $E$. Let $p_! \mathcal{L}$ be the following local system on $X$. Its group at $x \in X$ is the direct sum

$$(p_! \mathcal{L})_x = \bigoplus_{e \in p^{-1}(x)} \mathcal{L}_e,$$

and the transport along a path $\gamma$ from $x$ to $y$ sends an element $a$ of the summand $\mathcal{L}_e$ to the transport of $a$ along the lift $\tilde\gamma$ of $\gamma$ that starts at $e$, an element of the summand $\mathcal{L}_{\tilde\gamma(1)}$.

1. For every $n \ge 0$ there is an isomorphism

    $$H_n(X; p_! \mathcal{L}) \cong H_n(E; \mathcal{L}).$$

    It is induced by the isomorphism of chain complexes that sends a singular simplex $\sigma$ of $X$ with first vertex $v_0$ and a coefficient $a \in \mathcal{L}_e$, $p(e) = \sigma(v_0)$, to the lift $\tilde\sigma$ of $\sigma$ with $\tilde\sigma(v_0) = e$ and the same coefficient $a$.
2. Let $e_0 \in E$, $x_0 = p(e_0)$, $\pi = \pi_1(X, x_0)$ and $H = \pi_1(E, e_0)$. The group ring $\mathbb{Z}[\pi]$ is a right $\mathbb{Z}[H]$-module by the homomorphism $p_* : H \to \pi$. The group $(p_! \mathcal{L})_{x_0}$ with the action of $\pi$ by transport is isomorphic to the induced module

    $$\mathbb{Z}[\pi] \otimes_{\mathbb{Z}[H]} \mathcal{L}_{e_0}.$$

    The isomorphism sends $g \otimes a$ to the transport of $a$ along the lift that starts at $e_0$ of a loop in the class $g$.

In particular, if $\mathcal{L}$ is the constant system with the group $\mathbb{Z}$, then $H_n(E; \mathbb{Z})$ is the homology of $X$ with coefficients in the local system of the free abelian groups on the fibres of $p$, and the group of this local system at $x_0$ is $\mathbb{Z}[\pi] \otimes_{\mathbb{Z}[H]} \mathbb{Z}$.

## Expansion

A singular simplex of $X$ has exactly one lift to $E$ with a given first vertex over its own first vertex. So the simplices of $X$ with a coefficient in one summand of $p_! \mathcal{L}$ correspond to the simplices of $E$ with a coefficient in $\mathcal{L}$. The first edge of the lift is the lift of the first edge, so the two boundary maps correspond as well. For the second part, the points of the fibre over $x_0$ correspond to the left cosets of $p_*(H)$ in $\pi$: the coset of $g$ gives the endpoint of the lift of a loop in the class $g$ that starts at $e_0$. As $p_*$ is injective, the induced module is a direct sum of copies of $\mathcal{L}_{e_0}$, one for each coset, and the transport maps each copy isomorphically onto the summand at the corresponding point. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Davis and Kirk for the homology of a covering space as homology of the base with local coefficients, compare the statement and the conventions for left and right modules with it and give the place.

## Depends on

- [Local coefficient systems](../../local-coefficients.md)
- [Singular homology with local coefficients](../../homology-with-local-coefficients.md)
- [Path-connected space](../../../../general-topology/connectedness/path-connected-space.md)
- [Fundamental group at a base point](../../../fundamental-group/fundamental-group.md)
- [Monoid algebra and group algebra](../../../../../RepresentationTheory/representations-of-groups/representations-as-modules-over-monoid-algebras/monoid-algebra.md), for the group rings
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md), for the free abelian groups on the fibres

## Proof depends on

- [Is Serre Fibration of is Covering Map](../../../homotopy-theory/serre-fibrations/is-serre-fibration-of-is-covering-map.md), for the lifts of simplices
- [Lifting a concatenation of paths](../../../homotopy-theory/homotopy-lifting-for-covering-spaces/lifting-a-concatenation-of-paths.md)
- [Mem range map Of Eq iff monodromy eq](../../../deck-transformation-groups/mem-range-map-of-eq-iff-monodromy-eq.md), for the cosets
- [Exists monodromy eq](../../../deck-transformation-groups/exists-monodromy-eq.md), for the transitive action on the fibre

## Sources

- J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, Graduate Studies in Mathematics 35, American Mathematical Society, 2001 (not read; unverified).
