# Equivariant maps are sections of the associated bundle

Let $G$ be a topological group, $p:P\to B$ a [principal $G$-bundle](principal-bundle-classes.md) and $Y$ a right $G$-space. Let $E=P\times_GY$ be the associated bundle, the orbit space of $P\times Y$ under $(x,y)g=(xg,yg)$, with the projection $q:E\to B$, $q[x,y]=p(x)$. For $x\in P$ with $p(x)=b$ the map $y\mapsto[x,y]$ is a bijection from $Y$ onto $q^{-1}(b)$.

For a subspace $A\subseteq B$ there is a bijection between the continuous $G$-equivariant maps $u:P|_A\to Y$ and the continuous sections $s:A\to E$ of $q$ over $A$, given by

$$
s(p(x))=[x,u(x)]\qquad(x\in P|_A).
$$

It commutes with the restriction to a smaller subspace. In particular an equivariant map $P|_A\to Y$ extends to an equivariant map $P\to Y$ if and only if the corresponding section over $A$ extends to a section over $B$.

## Depends on

- [Principal bundles and associated bundles](principal-bundle-classes.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
