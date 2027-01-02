# Functoriality of the positive homotopy groups

Fix an integer $n\ge 1$ and let $I=[0,1]$. To each pointed topological space $(X,x_0)$ assign its [homotopy group](homotopy-group.md) $\pi_n(X,x_0)$. A representative $\alpha\colon I^n\to X$ is continuous and sends the boundary $\partial I^n$ to $x_0$. Its class $[\alpha]$ is taken up to [homotopy relative to the boundary](homotopy-relative-subset.md).

Every [continuous map](../../../topological-spaces/continuous-map.md) $f\colon (X,x_0)\to (Y,y_0)$ between pointed spaces with $f(x_0)=y_0$ induces a well-defined [group homomorphism](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

$$f_*\colon \pi_n(X,x_0)\to\pi_n(Y,y_0),\qquad f_*[\alpha]=[f\circ\alpha].$$

This assignment is functorial. For a continuous map $g\colon Y\to Z$ to a pointed space $(Z,z_0)$ with $g(y_0)=z_0$, we have $(g\circ f)_*=g_*\circ f_*$. Also $(\mathrm{id}_X)_*$ is the identity on $\pi_n(X,x_0)$.

## Proof sketch

Postcomposition with $f$ sends the boundary value $x_0$ to $y_0$ and [preserves homotopies fixed on the boundary](../../map-of-eq-2.md), so it gives a [map on classes](../../map-of-eq-3.md). It [commutes with concatenation](../../map-of-eq-trans-at.md) because it acts separately on the two halves of the cube. For the [cubical group law](homotopy-group-group-structure.md), the product $[\alpha]\cdot[\beta]$ runs $\beta$ first and $\alpha$ second. Hence $f_*$ [preserves products](../../map-of-eq-monoid-hom.md). It also preserves the first-coordinate sum, since $a+b=b\cdot a$ for any two classes $a,b$ in either group. The functor laws follow from associativity and the identity laws for composition of maps.

## Remarks

For $n \ge 1$, concatenation in the first coordinate is well defined on homotopy classes rel $\partial I^n$ of maps $(I^n, \partial I^n) \to (X, x_0)$ and makes $\pi_n(X, x_0)$ a group, with the class of the constant map as identity and the class of $(s_1,\dots,s_n)\mapsto\alpha(1-s_1,s_2,\dots,s_n)$ as inverse of $[\alpha]$. Homotopy relative to a subset $A$: a homotopy $H\colon X \times [0,1] \to Y$ between continuous maps of topological spaces with $H(a,t) = H(a,0)$ for all $a \in A$ and $t \in [0,1]$.

## Sources

- ATLAS, [`PointedTopCat.homotopyGroupFunctor` and `PointedTopCat.homotopyGroupFunctor_map_mk`](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/MathlibExt/Topology/Homotopy/HomotopyGroupFunctor.lean#L49-L60).
- ATLAS, [postcomposition on cubes and their homotopy classes](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L59-L127).
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.1 (not read; unverified).
