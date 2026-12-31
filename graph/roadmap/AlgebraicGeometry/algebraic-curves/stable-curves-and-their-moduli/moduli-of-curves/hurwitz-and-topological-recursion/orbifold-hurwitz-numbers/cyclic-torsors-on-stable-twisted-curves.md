# Torsors under a cyclic group on stable twisted curves

Let $r\ge1$ and $g,n\ge0$ be integers with $2g-2+n>0$. All stacks here are over $\mathbb C$.

A *twisted $n$-pointed curve* over a scheme $S$ is a flat and proper Deligne–Mumford stack $\mathcal C\to S$ of finite presentation, whose geometric fibres are connected of dimension one with at most nodes as singularities, together with disjoint closed substacks $\Sigma_1,\dots,\Sigma_n$ in the locus where $\mathcal C\to S$ is smooth. The map from $\mathcal C$ to its coarse space $C$ is an isomorphism away from the $\Sigma_i$ and the nodes, and étale locally there are the following models, with an integer $m\ge1$ that may depend on the point.

- Near a point of $\Sigma_i$: the quotient of $\operatorname{Spec}A[\xi]$ by the group $\mu_m$ of $m$-th roots of unity, where $S=\operatorname{Spec}A$, the root $\zeta$ acts by $\xi\mapsto\zeta\xi$, and $\Sigma_i$ is given by $\xi=0$.
- Near a node: the quotient of $\operatorname{Spec}A[\xi,\eta]/(\xi\eta-t)$ by $\mu_m$ for some $t\in A$, where $\zeta$ acts by $(\xi,\eta)\mapsto(\zeta\xi,\zeta^{-1}\eta)$.

The twisted curve is *stable of genus $g$* if $C$ with the images of the $\Sigma_i$ is a [stable $n$-pointed curve](../../stable-curves-and-deligne-mumford/prestable-and-stable-marked-curve.md) of genus $g$ over $S$.

The stack $\overline{\mathcal M}_{g,n}(B\mathbb Z_r)$ has as objects over $S$ the pairs of a stable twisted $n$-pointed curve $\mathcal C\to S$ of genus $g$ and a torsor $\mathcal P\to\mathcal C$ under the constant group $\mathbb Z_r=\mathbb Z/r\mathbb Z$ whose total space $\mathcal P$ is an algebraic space. Its morphisms are the cartesian ones. No sections of the gerbes $\Sigma_i\to S$ are part of the data.

*Monodromy.* Let $x_i$ be the image of $\Sigma_i$ in the coarse curve $C$ of an object over $\mathbb C$, and let $p$ be a point of $\mathcal P$ over a punctured disc around $x_i$. The lift from $p$ of the loop once around $x_i$ in the positive direction ends at $a_i\cdot p$ for one element $a_i\in\mathbb Z_r$, which does not depend on the choices. The $a_i$ are locally constant in families, and for $a\in\mathbb Z_r^n$ the open and closed substack where $(a_1,\dots,a_n)=a$ is $\overline{\mathcal M}_{g,n}(B\mathbb Z_r;a)$.

*Cotangent line classes.* Let $\pi\colon\overline{\mathcal M}_{g,n}(B\mathbb Z_r)\to\overline{\mathcal M}_{g,n}$ be the map to the coarse pointed curve. The class $\bar\psi_i$ is the pullback $\pi^*\psi_i$ of the [cotangent line class](../../tautological-ring/psi-classes-on-mbar-gn.md).

## Depends on

- [Prestable and stable $n$-marked nodal curves](../../stable-curves-and-deligne-mumford/prestable-and-stable-marked-curve.md)
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/psi-classes-on-mbar-gn.md)
- [Classifying stack of a group algebraic space and fppf torsors](../../../../../algebraic-stacks/fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md)
- [Moduli of finite-group covers with prescribed local monodromy](../moduli-of-finite-group-covers-with-prescribed-local-monodromy.md), for the case of a smooth curve

## Proof depends on

- [Classifying stack of a group algebraic space and fppf torsors](../../../../../algebraic-stacks/fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md), for the action of the stabilizer group of a point of $\Sigma_i$ on the fibre of $\mathcal P$, through which the monodromy $a_i$ is well defined and locally constant

## Expansion

First find the place of these definitions in D. Abramovich, A. Corti and A. Vistoli, *Twisted bundles and admissible covers*, Communications in Algebra 31 (2003), and compare them, in particular the condition on $\mathcal P$ and the absence of sections of the gerbes. A good expansion gives twisted curves, the stack of torsors and the monodromy at a marking a page each.

## Related topics

- [Moduli of untwisted roots on stable pointed curves](../../tautological-ring/untwisted-roots-on-stable-pointed-curves.md)

## Sources

- P. Johnson, R. Pandharipande, and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), pp. 171–198, [https://doi.org/10.1307/mmj/1301586310](https://doi.org/10.1307/mmj/1301586310), Theorem 1, for the use of this stack.
