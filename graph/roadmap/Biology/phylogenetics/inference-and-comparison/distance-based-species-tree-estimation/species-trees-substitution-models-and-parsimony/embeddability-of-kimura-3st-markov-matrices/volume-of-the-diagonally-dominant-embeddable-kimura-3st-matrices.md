# Volume of the diagonally dominant embeddable Kimura 3ST matrices

For real $x,y,z$ let $M(x,y,z)$ be the Kimura 3ST matrix with first row $(a,b,c,d)$, where

$$a=\tfrac14(1+x+y+z),\quad b=\tfrac14(1+x-y-z),\quad c=\tfrac14(1-x+y-z),\quad d=\tfrac14(1-x-y+z);$$

its eigenvalues are $1,x,y,z$. The set of $(x,y,z)\in\mathbb R^3$ for which $M(x,y,z)$ is embeddable, that is, equal to $e^Q$ for some rate matrix $Q$, and diagonally dominant, that is, $a\ge b+c+d$, has Lebesgue measure

$$
\frac{13}{3}-6\log2\approx0.17445 .
$$

## Depends on

- [Embeddability and rate identifiability of Kimura 3ST Markov matrices](k3-embeddability-and-generic-rate-identifiability.md)
- [Rate matrix](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Proof depends on

- [Embeddability and rate identifiability of Kimura 3ST Markov matrices](k3-embeddability-and-generic-rate-identifiability.md): up to a set of measure zero, the embeddable matrices are those with $x,y,z>0$, $x\ge yz$, $y\ge xz$, $z\ge xy$.

## Expansion

1. The part of the embeddable set with $x+y+z < 1$ is, up to a set of volume $0$, the simplex $x,y,z>0$, $x+y+z < 1$ without the sets $z < xy$, $y < xz$ and $x < yz$, which are pairwise disjoint there.
2. Each of these three sets has volume $\frac{17}{12}-2\log2$ in the simplex.
3. Source check: compare the value above with the approximate volume of the diagonally dominant embeddable matrices in Theorem 4.1 (f) of the arXiv version cited below.

## Sources

- Jordi Roca-Lacostena, Jesús Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", Journal of Theoretical Biology 445 (2018), 128–135, <https://doi.org/10.1016/j.jtbi.2018.02.005>. Published version of arXiv:1703.02263, cited next; locators there refer to the arXiv version (not read; unverified).
- J. Roca-Lacostena, J. Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", arXiv:1703.02263 (2017), Theorem 4.1, for the eigenvalue coordinates and the volumes of sets of Kimura 3ST Markov matrices (not read; unverified). <https://doi.org/10.48550/arXiv.1703.02263> The main result, the exact value $\frac{13}{3}-6\log2$, is derived here. An earlier version of the page [Embeddability and rate identifiability of Kimura 3ST Markov matrices](k3-embeddability-and-generic-rate-identifiability.md) gave about $0.20336$ for this volume, with a reference to Theorem 4.1; that figure disagrees with the value above and was not checked against the article.
