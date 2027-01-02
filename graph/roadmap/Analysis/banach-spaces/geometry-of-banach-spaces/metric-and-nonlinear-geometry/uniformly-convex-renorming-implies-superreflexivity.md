# Uniformly convex renorming implies superreflexivity

**Theorem (James and Enflo; special case of the crude finite representability criterion described by Naor, §§1 and 5).** Let $(X,\|\cdot\|_X)$ be a real Banach space. Suppose there is a norm $|\cdot|$ on $X$ equivalent to its original norm $\|\cdot\|_X$: there are constants $0<c\leq C$ such that $c\|x\|_X\leq |x|\leq C\|x\|_X$ for every $x\in X$. Suppose $|\cdot|$ is uniformly convex: for each $\varepsilon\in(0,2]$ there is a $\delta>0$ such that whenever $x,y\in X$ satisfy $|x|\leq 1$, $|y|\leq 1$, and $|x-y|\geq\varepsilon$, one has $|(x+y)/2|\leq 1-\delta$.

Let $(Y,\|\cdot\|_Y)$ be a real Banach space finitely representable in $(X,\|\cdot\|_X)$: for each finite-dimensional linear subspace $E\subseteq Y$ and each $\eta>0$, there is a linear map $T:E\to X$ such that for every $z\in E$,

$$
\|z\|_Y\leq \|Tz\|_X\leq (1+\eta)\|z\|_Y.
$$

Then $Y$ is reflexive: its canonical evaluation map into the continuous bidual is surjective.

Naor's criterion asks only for one distortion bound common to all finite-dimensional subspaces of $Y$. The hypothesis above implies it, since $\eta=1$ gives the common bound $2$, but is stronger. The plane with the supremum norm embeds in the Euclidean plane with distortion $\sqrt2$, yet not with distortion arbitrarily close to $1$, by the parallelogram law.

## Sources

- A. Naor, *An introduction to the Ribe program*, Jpn. J. Math. 7 (2012), 167–233, <https://doi.org/10.1007/s11537-012-1222-7>, §1 (crude finite representability) and §5, opening paragraph ([arXiv:1205.5993v1, p. 29](https://arxiv.org/pdf/1205.5993v1#page=29)).
