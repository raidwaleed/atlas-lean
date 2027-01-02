# Trivial regime of approximate local min-max equilibria

Let $K$ be the set of the points $(x,y)\in[0,1]^{d_1}\times[0,1]^{d_2}$ that satisfy finitely many affine inequalities $g_j(x,y)\le0$. Let $f$ be a real function on $[0,1]^{d_1}\times[0,1]^{d_2}$ that is $G$-Lipschitz on $K$ with $G>0$, that is,

$$
|f(x,y)-f(x',y')|\le G\sqrt{\|x-x'\|^2+\|y-y'\|^2}\quad\text{for all }(x,y),(x',y')\in K,
$$

where $\|\cdot\|$ is the Euclidean norm, and let $\varepsilon$ and $\delta$ be real numbers with $\delta<\varepsilon/G$. Then every point of $K$ is an [$(\varepsilon,\delta)$-local min-max equilibrium](../continuous-local-search-and-gradient-descent/approximate-local-min-max-equilibrium.md).

## Proof sketch

Let $(x^*,y^*)\in K$. If $(x,y^*)\in K$ and $\|x-x^*\|\le\delta$, then $|f(x,y^*)-f(x^*,y^*)|\le G\delta<\varepsilon$, so $f(x^*,y^*) < f(x,y^*)+\varepsilon$. If $(x^*,y)\in K$ and $\|y-y^*\|\le\delta$, then $f(x^*,y^*)>f(x^*,y)-\varepsilon$ in the same way.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623 (not read; unverified).
