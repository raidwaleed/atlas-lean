# The homomorphism of étale fundamental groups given by a morphism and a path

For a geometric point $\bar z$ of a scheme $Z$, with values in an algebraically closed field, let
$F_{\bar z}$ be the functor of geometric points over $\bar z$ on the finite étale coverings of $Z$, and let
$\pi_1(Z, \bar z) = \operatorname{Aut}(F_{\bar z})$, with its profinite topology. A **path** in $Z$ from
$\bar z$ to $\bar z'$ is an isomorphism of functors $F_{\bar z} \to F_{\bar z'}$.

Let $f \colon X \to Y$ be a morphism of schemes, let $\bar x$ and $\bar y$ be geometric points of $X$ and
$Y$, and write $f(\bar x) = f \circ \bar x$. For a finite étale covering $W$ of $Y$, the projection
$X \times_Y W \to W$ identifies $F_{\bar x}(X \times_Y W)$ with $F_{f(\bar x)}(W)$. Let $\gamma$ be a path in
$Y$ from $f(\bar x)$ to $\bar y$.

1. The formula
   $f_\gamma(\sigma)_W = \gamma_W \circ \sigma_{X \times_Y W} \circ \gamma_W^{-1}$ defines a continuous
   homomorphism $f_\gamma \colon \pi_1(X, \bar x) \to \pi_1(Y, \bar y)$. If $\bar y = f(\bar x)$ and $\gamma$ is
   the identity, it is denoted $f_*$.
2. Every path in $Y$ from $f(\bar x)$ to $\bar y$ is $\delta\gamma$ for a unique $\delta \in \pi_1(Y, \bar y)$,
   and $f_{\delta\gamma}(\sigma) = \delta f_\gamma(\sigma) \delta^{-1}$ for all $\sigma \in \pi_1(X, \bar x)$.
3. Let $g \colon Y' \to Y$ be a morphism of schemes, and let $\bar z$ and $\bar y'$ be geometric points of $Y'$
   with $g(\bar z) = f(\bar x)$ and $g(\bar y') = \bar y$. A path $\beta$ in $Y'$ from $\bar z$ to $\bar y'$ gives a
   path $g(\beta)$ in $Y$ from $f(\bar x)$ to $\bar y$, with $g(\beta)_W = \beta_{Y' \times_Y W}$. For another such
   path $\beta'$ one has $g(\beta') = \delta g(\beta)$ with $\delta$ in the image of
   $g_* \colon \pi_1(Y', \bar y') \to \pi_1(Y, \bar y)$.
4. Let $h \colon Y \to S$ be a morphism of schemes. Then $h_* \circ f_\gamma = (h \circ f)_{h(\gamma)}$, where
   $h(\gamma)$ is the path in $S$ from $h(f(\bar x))$ to $h(\bar y)$ given by $\gamma$ as in 3.

## Depends on

- [The geometric fibre functor on finite étale coverings](geometric-fibre-functor-on-finite-etale-coverings.md)
- [The arithmetic fundamental group is the automorphism group of the fibre functor](arithmetic-fundamental-group-is-aut-of-the-fibre-functor.md)
- [Fibre Automorphism Topology](../../etale-fibre-frobenius/fibre-automorphism-topology.md)

## Related topics

- [Transport Fibre Automorphism](../../etale-fibre-frobenius/transport-fibre-automorphism.md): the case where $f$
  is the identity.

## Sources

- H. W. Lenstra, *Galois theory for schemes*, course notes, Mathematisch Instituut Leiden (electronic edition), Theorem 3.20, for the
  continuous homomorphism given by an exact functor of Galois categories and an isomorphism of fibre functors
  (not read; unverified).
- The Stacks Project, Lemma 0BN5, for the same homomorphism (not read; unverified).
- The form for morphisms of schemes and the proof are derived here.
