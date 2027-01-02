# Resolvent Schur complement formula and Ward identity

Let $N \ge 2$ be an integer, let $H = (h_{ij})_{1 \le i, j \le N}$ be a Hermitian complex $N \times N$ matrix, and let $z = E + i\eta$ with $E$ real and $\eta > 0$. Because $H$ has real spectrum, $H - zI$ is invertible, and its **resolvent** (or Green function) is $G(z) := (H - zI)^{-1}$. For $1 \le k \le N$ let $H^{(k)}$ be the $(N - 1) \times (N - 1)$ matrix obtained from $H$ by deleting row $k$ and column $k$, with its rows and columns still indexed by the $a \in \{1, \dots, N\}$ with $a \ne k$. It is again Hermitian, so $H^{(k)} - zI$ is invertible, and $G^{(k)}(z) := (H^{(k)} - zI)^{-1}$. Then:

1. **Schur complement (diagonal) formula:** for every $1 \le i \le N$, the denominator $h_{ii} - z - \sum_{a, b \ne i} h_{ia} G_{ab}^{(i)}(z) h_{bi}$ has strictly negative imaginary part (in particular, is nonzero), and

    $$
    G_{ii}(z) = \left(h_{ii} - z - \sum_{a, b \ne i} h_{ia} G_{ab}^{(i)}(z) h_{bi}\right)^{-1}, \qquad \operatorname{Im} G_{ii}(z) > 0.
    $$

2. **Off-diagonal and minor-removal identities:** for all $i, j \in \{1, \dots, N\}$ with $i \ne j$,

    $$
    G_{ij}(z) = -G_{ii}(z) \sum_{a \ne i} h_{ia} G_{aj}^{(i)}(z) = -G_{jj}(z) \sum_{b \ne j} G_{ib}^{(j)}(z) h_{bj},
    $$

    and for all $i, j, k \in \{1, \dots, N\}$ with $i \ne k$ and $j \ne k$ (the case $i = j$ included),

    $$
    G_{ij}(z) - G_{ij}^{(k)}(z) = \frac{G_{ik}(z) G_{kj}(z)}{G_{kk}(z)},
    $$

    where $G_{kk}(z) \ne 0$ since $\operatorname{Im} G_{kk}(z) > 0$.

3. **Ward identity:** for every $1 \le i \le N$,

    $$
    \sum_{j=1}^N |G_{ij}(z)|^2 = \frac{\operatorname{Im} G_{ii}(z)}{\eta}.
    $$

## Remarks

The same notation is used for several deleted indices. For any subset $T \subset \{1, \dots, N\}$ with $T \ne \{1, \dots, N\}$, let $H^{(T)}$ denote the $(N - |T|) \times (N - |T|)$ minor obtained by removing rows and columns indexed by $T$, and let $G^{(T)}(z) := (H^{(T)} - zI)^{-1}$, which exists because $H^{(T)}$ is again Hermitian; $G^{(i)}(z)$ is the case $T = \{i\}$. This is not part of the formal statement.

## Sources

- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Section 4, Lemma 4.5.
