# A normed plane whose unit disc has extreme points accumulating at ±e₁

For each integer $i$, let $l_i$ be the line through the origin and the point $(i,1)$ of $\mathbb R^2$, and let $v_i=(i,1)/\sqrt{i^2+1}$ be the point where $l_i$ meets the Euclidean unit circle in the upper half-plane. Write $e_1=(1,0)$ and $e_2=(0,1)$, so that $e_2=v_0$. Let $E=\{\pm v_i:i\in\mathbb Z\}\cup\{\pm e_1\}$ and let $D$ be the [convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md) of $E$ in $\mathbb R^2$. The normed plane $X$ is the real vector space $\mathbb R^2$ with the [norm](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) whose closed unit disc is $D$, that is, $\lVert x\rVert=\min\{t\ge 0:x\in tD\}$.

## Remarks

The source's claims beyond the statement above. The set $E$ is closed and bounded, it is mapped to itself by $x\mapsto-x$, and $D$ can serve as the closed unit disc of a norm. The norm of $X$ is invariant under the reflections in both coordinate axes. The unit circle of $X$, the boundary of $D$, is the union of the segments $\pm[v_i,v_{i+1}]$ for $i\in\mathbb Z$ and the two points $\pm e_1$. The extreme points of $D$ are the points of $E$, and $\pm e_1$ are the only points at which extreme points of $D$ accumulate (§5.1, p. 36).

## Depends on

- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §5.1, pp. 35–36 (the space $X$, its unit disc and Figure 4). <https://arxiv.org/abs/0904.3482v3>
