# The two curves above a separating curve

Let $S$ be a closed connected oriented smooth surface and $C\subset S$ a smoothly embedded circle such that $S\setminus C$ is not connected. Then $S\setminus C$ has two components; let $L$ and $R$ be their closures, which are compact connected surfaces with boundary $C$. Let $p:E\to S$ be a [double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md) with character $\phi$, and let $\phi_L$ and $\phi_R$ be its restrictions to loops in $L$ and in $R$.

There are always two circles $C_1$ and $C_2$ above $C$, each mapped homeomorphically onto $C$. Moreover:

1. If $\phi_L\ne0$ and $\phi_R\ne0$, then $E$ is connected, $E\setminus C_1$ and $E\setminus C_2$ are connected, and $E\setminus(C_1\cup C_2)$ has exactly two components.
2. If exactly one of $\phi_L$, $\phi_R$ is zero, then $E$ is connected, $E\setminus C_1$ and $E\setminus C_2$ have exactly two components each, and $E\setminus(C_1\cup C_2)$ has exactly three.
3. If $\phi_L=\phi_R=0$, then $\phi=0$, and $E$ is the disjoint union of two copies of $S$. Each copy contains one of the two circles, $E\setminus C_1$ and $E\setminus C_2$ have exactly three components each, and $E\setminus(C_1\cup C_2)$ has exactly four.

So the number of circles above $C$ does not tell whether one of them separates $E$.

## Depends on

- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)
- [The circles above an embedded circle in a double cover](circles-above-a-circle-in-a-double-cover.md)

## Proof depends on

- [Connected double covers and nonzero characters](../../algebraic-topology/covering-spaces-and-quotient-coverings/connected-double-covers-and-nonzero-characters.md)
- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md), for a tube around $C$, for the two sides of $C$ and for $[C]=0$ in the homology of each side
- [First homology is the abelianized fundamental group](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Seifert–van Kampen theorem for fundamental groupoids](../../not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md), for item 3

## Proof sketch

*Two circles.* The group $\mathbb Z/2$ is abelian of exponent two, so $\phi$ factors through $H_1(S;\mathbb Z/2)$. The circle $C$ bounds $L$, so its class is zero and $\phi(C)=0$. Hence there are two circles above $C$, and each is mapped homeomorphically onto $C$.

*A graph.* If $\phi_L\ne0$, some loop in $L$ exchanges the two sheets, and the part of $E$ above $L$ is connected. If $\phi_L=0$, this part consists of two copies of $L$. The same holds for $R$. Draw a graph with one vertex for each component above $L$ and for each component above $R$. Draw one edge for each of the circles $C_1$ and $C_2$, between the two components that meet along it. Each component is a connected surface with connected interior, and both circles have collars. So removing one or both circles from $E$ leaves as many components as removing the corresponding edges leaves in the graph.

- *Item 1.* If $\phi_L$ and $\phi_R$ are both nonzero, there are two vertices, joined by two parallel edges. The graph stays connected without one of the edges. Without both it has two components.
- *Item 2.* If exactly one of them is zero, there are three vertices. The two copies of that side are joined to the connected surface above the other side by one edge each. Each edge is a bridge, so removing it leaves two components. Removing both leaves three.
- *Item 3.* If both are zero, take a base point on $C$. By van Kampen's theorem the loops in $L$ and in $R$ generate $\pi_1(S)$, so $\phi=0$, and $E$ consists of two copies of $S$. The graph consists of two separate edges. Removing one of them leaves three components, and removing both leaves four.

## Expansion

- Source check: compare with the separating case in E.88(8) and its solution in Paulin's notes.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, with the solution on pp. 294–296, for the lifts of a curve to double covers of a surface. The statement in this form is derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
