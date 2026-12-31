# Partial map classifiers in an elementary topos

Let $\mathcal E$ be an elementary topos and $B$ an object of $\mathcal E$. A *partial map* from an object $A$ to $B$ is a pair of a monomorphism $m \colon U \to A$ and an arrow $f \colon U \to B$.

There are an object $\widetilde B$ and a monomorphism $\eta_B \colon B \to \widetilde B$ of $\mathcal E$ such that for every object $A$ and every partial map $(m, f)$ from $A$ to $B$ there is exactly one arrow $\hat f \colon A \to \widetilde B$ for which the square

$$\begin{array}{ccc} U & \xrightarrow{\ f\ } & B \\ {\scriptstyle m} \downarrow & & \downarrow {\scriptstyle \eta_B} \\ A & \xrightarrow{\ \hat f\ } & \widetilde B \end{array}$$

commutes and is a pullback.

## Expansion

Let $t \colon 1 \to \Omega$ be the subobject classifier. The slice category $\mathcal E / \Omega$ is an elementary topos, in particular cartesian closed, and so the pullback functor $t^* \colon \mathcal E / \Omega \to \mathcal E$ along $t$ has a right adjoint $\Pi_t$. Let $p \colon \widetilde B \to \Omega$ be the object $\Pi_t(B)$ of the slice. An arrow $A \to \widetilde B$ is the same as an arrow $\chi \colon A \to \Omega$ together with an arrow $t^*(\chi) \to B$, and $t^*(\chi)$ is the subobject of $A$ that $\chi$ classifies. Since $t$ is a monomorphism, the counit $t^*(\Pi_t(B)) \to B$ is an isomorphism, which identifies $B$ with the pullback of $t$ along $p$; this gives $\eta_B$. For $\hat f$ one takes the arrow that belongs to the classifying arrow of $m$ and to $f$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Mac Lane and Moerdijk for partial map classifiers, compare the statement with it and give the place.

## Depends on

- [Elementary topos](../../topos-theory/elementary-toposes/is-topos.md)
- [The pullback condition for a commutative square](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)

## Proof depends on

- [Subobject classifier data: definition](../../topos-theory/subobject-classifier-data/statement.md)
- [Fundamental theorem of topos theory](../../topos-theory/elementary-toposes/fundamental-topos-theory.md)
- [Of Closed Over](../../topos-theory/exponentiable-morphisms-and-dependent-products/of-closed-over.md), for the right adjoint of the pullback functor
- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md)
- [A limiting cone for the pasted rectangle](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/horizontal-pasting-of-pullback-squares/a-limiting-cone-for-the-pasted-rectangle.md)
- [The pullback of a monomorphism is a monomorphism](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullback-of-a-monomorphism-is-a-monomorphism.md)

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*, Universitext, Springer, 1992 (not read; unverified).
- P. T. Johnstone, *Topos Theory*, London Mathematical Society Monographs 10, Academic Press, 1977 (not read; unverified).
