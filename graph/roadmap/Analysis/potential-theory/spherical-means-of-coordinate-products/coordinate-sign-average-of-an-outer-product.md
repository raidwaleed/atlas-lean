# Coordinate sign average of an outer product

**Lemma.** Let $d\ge 2$ be an integer, let $v=(v_1,\ldots,v_d)$ be a vector in [Euclidean space](../../function-spaces/radial-sobolev-embedding/rn.md) $\mathbb R^d$, and let $\mathcal D_d$ be the set of diagonal $d\times d$ matrices whose diagonal entries are independently chosen from $\{-1,1\}$. Write $T$ for transpose and $[A]_{ij}$ for the entry of a matrix $A$ in row $i$ and column $j$. For $1\le i,j\le d$,

$$
\left[2^{-d}\sum_{D\in\mathcal D_d}(Dv)(Dv)^T\right]_{ij}
=
\begin{cases}
v_i^2,& i=j,\\
0,& i\ne j.
\end{cases}
$$

## Proof sketch

Let $\varepsilon_1,\ldots,\varepsilon_d$ be the diagonal entries of $D$. The entry in row $i$ and column $j$ of $(Dv)(Dv)^T$ is $\varepsilon_i\varepsilon_jv_iv_j$. For $i=j$ it is $v_i^2$ for each of the $2^d$ matrices. For $i\ne j$, changing the sign $\varepsilon_i$ pairs the matrices of $\mathcal D_d$ so that the two entries of each pair have sum $0$.

## Sources

- J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, [*Open and closed random walks with fixed edgelengths in $\mathbb R^d$*](https://www.math.colostate.edu/~clayton/research/papers/closure.pdf#page=15), author version dated 4 June 2018, *Journal of Physics A* **51** (2018), 434002, §4.4, proof of Proposition 15, p. 15, the entrywise computation and the count of sign assignments immediately following it (not read; unverified).
