# Homology with coefficients in the fibres of a universal cover is the homology of the cover

Let $Y$ be a path-connected, locally path-connected and semilocally simply connected space, and let $q\colon \widetilde Y \to Y$ be a covering map with $\widetilde Y$ simply connected, a [universal cover](exists-is-covering-map-simply-connected.md). Let $\Lambda_q$ be the [local system](../homology-cohomology/local-coefficients.md) on $Y$ whose group at $y$ is the free abelian group $\mathbb Z[q^{-1}(y)]$ on the fibre, and whose transport along the class of a path $\gamma$ from $y$ to $y'$ sends a point $\tilde y \in q^{-1}(y)$ to the endpoint of the lift of $\gamma$ that starts at $\tilde y$.

1. For every singular simplex $\sigma\colon \Delta^k \to Y$ with first vertex $v_0$ and every $\tilde y \in q^{-1}(\sigma(v_0))$ there is exactly one continuous $\tilde\sigma\colon \Delta^k \to \widetilde Y$ with $q \circ \tilde\sigma = \sigma$ and $\tilde\sigma(v_0) = \tilde y$.
2. The homomorphisms $\Phi_q$ that send the simplex $\sigma$ with the coefficient $\tilde y$ to the singular simplex $\tilde\sigma$ form an isomorphism from the chain complex of [singular chains with coefficients in $\Lambda_q$](../homology-cohomology/homology-with-local-coefficients.md) onto the integral singular chain complex of $\widetilde Y$. Hence $H_k(Y; \Lambda_q) \cong H_k(\widetilde Y; \mathbb Z)$ for every $k \ge 0$.
3. Let $X$ be another space with the same three properties, $p\colon \widetilde X \to X$ a universal cover, $f\colon X \to Y$ a continuous map and $x_0 \in X$ a point such that $f_*\colon \pi_1(X, x_0) \to \pi_1(Y, f(x_0))$ is an isomorphism, and $\tilde f\colon \widetilde X \to \widetilde Y$ a continuous map with $q \circ \tilde f = f \circ p$. Define $\Lambda_p$ and $\Phi_p$ from $p$ as $\Lambda_q$ and $\Phi_q$ are defined from $q$. Let $f^*\Lambda_q$ be the local system on $X$ with the group $\mathbb Z[q^{-1}(f(x))]$ at $x$ and the transport of $\Lambda_q$ along $f \circ \gamma$ as transport along $\gamma$. Then $\tilde x \mapsto \tilde f(\tilde x)$ is an isomorphism of local systems $\Lambda_p \to f^*\Lambda_q$, and the square formed by $\Phi_p$, $\Phi_q$, the chain map $\tilde f_\#$ of $\widetilde X \to \widetilde Y$ and the chain map that sends $\sigma$ with a coefficient $a$ in $\Lambda_p$ to $f \circ \sigma$ with the coefficient $\tilde f(a)$ commutes. So, under the isomorphisms of item 2 and the isomorphism $\Lambda_p \cong f^*\Lambda_q$, the homomorphism $H_k(X; f^*\Lambda_q) \to H_k(Y; \Lambda_q)$ induced by $f$ is $\tilde f_*\colon H_k(\widetilde X; \mathbb Z) \to H_k(\widetilde Y; \mathbb Z)$.

## Depends on

- [Existence of universal covering spaces](exists-is-covering-map-simply-connected.md)
- [Local coefficient systems](../homology-cohomology/local-coefficients.md)
- [Singular homology with local coefficients](../homology-cohomology/homology-with-local-coefficients.md)
- [Integral singular homology](../homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Simply connected space](../simply-connected-spaces/simply-connected.md)

## Proof depends on

- [Is Serre Fibration of is Covering Map](../homotopy-theory/serre-fibrations/is-serre-fibration-of-is-covering-map.md), for the existence of the lifts in item 1
- [Sheets of a path-connected cover correspond to cosets of the image subgroup](number-of-sheets-equals-index-of-image-subgroup.md), for the bijectivity of $\tilde f$ on fibres in item 3

## Expansion

Compare with Hatcher's description of the homology of the universal cover as homology with coefficients in the group ring, cited below.

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H, Example 3H.2, p. 329 (not read; unverified), for the homology of the universal cover as homology with coefficients in the group ring.

The statement in this form and its proof are derived here.
