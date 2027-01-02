# Endpoint generating function of generalized Dyck paths

Let $S\subset\mathbb Z^2$ be a finite set of steps $(r,s)$ with $r>0$. The endpoint of a [generalized Dyck path](generalized-dyck-paths.md) $(\sigma_1,\dots,\sigma_\ell)$ with steps in $S$ is $\sigma_1+\cdots+\sigma_\ell\in\mathbb N^2$, the empty path having endpoint $(0,0)$.

The **endpoint generating function** is

$$F_S(x,y)=\sum_{(\sigma_1,\dots,\sigma_\ell)}x^{e_1}y^{e_2}\in\mathbb Z[[x,y]],$$

summed over all generalized Dyck paths with steps in $S$, where $(e_1,e_2)$ is the endpoint. That is, the coefficient of $x^{e_1}y^{e_2}$ is the number of generalized Dyck paths with steps in $S$ and endpoint $(e_1,e_2)$, and this number is finite.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, paragraph on Dyck, Motzkin, Schröder and generalized Dyck paths, printed p. 54. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
