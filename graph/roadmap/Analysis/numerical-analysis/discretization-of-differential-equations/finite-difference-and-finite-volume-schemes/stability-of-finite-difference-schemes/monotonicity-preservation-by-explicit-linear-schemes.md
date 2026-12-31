# Monotonicity preservation by explicit linear schemes

Let $r \ge 0$ be an integer, let $c_{-r}, \dots, c_r$ be real numbers, and let $S$ be the [explicit linear scheme](explicit-linear-scheme-on-the-integer-grid.md) with these coefficients, $(SU)_j = \sum_{m=-r}^{r} c_m U_{j+m}$ for $U : \mathbb{Z} \to \mathbb{R}$ and $j \in \mathbb{Z}$. Then $S$ maps every nondecreasing sequence $\mathbb{Z} \to \mathbb{R}$ to a nondecreasing sequence if and only if

$$
c_m \ge 0 \qquad \text{for every } m \text{ with } -r \le m \le r.
$$

See [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md) for schemes with this property that are also exact on quadratic data.

## Proof sketch

For an integer $i$, let $U_j = 1$ for $j \ge i$ and $U_j = 0$ for $j < i$. This sequence is nondecreasing, and $(SU)_j - (SU)_{j-1} = c_{i-j}$ when $|i - j| \le r$, so if $S$ preserves monotonicity, every coefficient is nonnegative. Conversely, for $U$ nondecreasing and nonnegative coefficients, $(SU)_j - (SU)_{j-1} = \sum_{m=-r}^{r} c_m (U_{j+m} - U_{j+m-1}) \ge 0$.

## Sources

- Wikipedia, "Godunov's theorem", revision of the article identified by oldid 1386241797: Theorem 1 (the linear scheme $\varphi^{n+1}_j = \sum_m \gamma_m \varphi^n_{j+m}$ is monotonicity preserving if and only if all $\gamma_m \ge 0$), with a proof testing the scheme on a step. <https://en.wikipedia.org/w/index.php?title=Godunov%27s_theorem&oldid=1386241797>
