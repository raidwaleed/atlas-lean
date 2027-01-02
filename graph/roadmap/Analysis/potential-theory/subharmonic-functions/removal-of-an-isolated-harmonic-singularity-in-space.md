# An isolated singularity of a harmonic function in dimension at least three is removable if the function grows more slowly than the Newtonian kernel

Let $n \ge 3$, let $U \subseteq \mathbb{R}^n$ be open, let $p \in U$, and let $u : U \setminus \{p\} \to \mathbb{R}$ be [harmonic](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md). If

$$\lim_{\substack{x \to p \\ x \ne p}} |x - p|^{n-2}\, u(x) = 0,$$

then there is exactly one harmonic function on $U$ that agrees with $u$ on $U \setminus \{p\}$. In particular, this holds if $u$ is bounded on $W \setminus \{p\}$ for some neighbourhood $W \subseteq U$ of $p$.

## Remarks

See [Removal of a planar harmonic singularity below logarithmic growth](../harmonic-functions-in-the-plane/isolated-harmonic-singularities/removal-below-logarithmic-growth.md) for the plane.

## Expansion

After a translation $p = 0$. Choose $r > 0$ such that the closed ball $\{|x| \le r\}$ is contained in $U$. The function $u$ is continuous on the sphere $|x| = r$. By the Poisson extension there is a continuous function $h$ on $\{|x| \le r\}$ that is harmonic on $\{|x| < r\}$ and equal to $u$ on the sphere. Put $w = u - h$ on $\{0 < |x| \le r\}$. This function is continuous there, harmonic on $\{0 < |x| < r\}$ and zero on the sphere. Since $h$ is bounded and $n \ge 3$, also $|x|^{n-2}\, w(x) \to 0$ as $x \to 0$.

Let $\varepsilon > 0$ and put $b(x) = \varepsilon\,(|x|^{2-n} - r^{2-n})$ for $x \ne 0$. The function $b$ is harmonic on $\mathbb{R}^n \setminus \{0\}$ and zero on the sphere $|x| = r$. There is $\delta_0$ with $0 < \delta_0 < r$ such that $|x|^{n-2}\, |w(x)| \le \varepsilon/2$ and $|x|^{n-2}\, r^{2-n} \le 1/2$ for $0 < |x| \le \delta_0$. For these $x$,

$$|w(x)| \le \tfrac{\varepsilon}{2}\,|x|^{2-n} \le b(x).$$

Fix $x_0$ with $0 < |x_0| < r$ and choose $\delta$ with $0 < \delta \le \delta_0$ and $\delta < |x_0|$. The functions $w - b$ and $-w - b$ are harmonic on $\{\delta < |x| < r\}$ and continuous on the closure of this set, and they are at most $0$ on the two spheres $|x| = \delta$ and $|x| = r$, which form its boundary. By the weak maximum principle they are at most $0$ at $x_0$, so

$$|w(x_0)| \le \varepsilon\,(|x_0|^{2-n} - r^{2-n}).$$

This holds for every $\varepsilon > 0$, so $w(x_0) = 0$. Therefore $u = h$ on $\{0 < |x| < r\}$, and the function that is equal to $u$ on $U \setminus \{0\}$ and to $h(0)$ at $0$ is harmonic on $U$. Two harmonic functions on $U$ that agree on $U \setminus \{0\}$ are continuous, so they agree at $0$ too. If $u$ is bounded near $0$, then $|x|^{n-2}\, u(x) \to 0$, because $n \ge 3$. This proof is not part of the statement.

- Source-check: look in the book of Axler, Bourdon and Ramey for the theorem on isolated singularities of bounded harmonic functions, compare the statement with it and give the place.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Poisson extension of continuous data on a Euclidean ball](../green-s-identities-and-green-s-functions/poisson-extension-on-a-ball.md)
- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Linear combinations of harmonic functions are harmonic](../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for the bound on $h$

## Sources

- S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Graduate Texts in Mathematics 137, Springer, 2001 (not read; unverified).
