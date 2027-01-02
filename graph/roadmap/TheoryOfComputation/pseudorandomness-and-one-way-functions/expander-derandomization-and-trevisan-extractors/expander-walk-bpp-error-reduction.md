# Randomness-efficient $\mathrm{BPP}$ error reduction via expander walks

**Majority on a spectral walk reduces the error from one third to an inverse power of two.** There is a positive integer $c$ such that for all nonnegative integers $b, r$ and every rotation map on $r$-bit vertices with $b$-bit edge labels and normalized nontrivial spectral norm at most $1/10$, the following holds. Let $X$ be an input type, $L$ a Boolean function on $X$, and $A(x; u)$ a Boolean function of the input and an $r$-bit seed. Suppose that on every input at most one third of the $r$-bit seeds give an answer different from $L(x)$. For every input $x$ and nonnegative integer $k$, at most a $2^{-k}$ fraction of the $r + b\,ck$-bit seeds give a majority different from $L(x)$ on the $ck + 1$ visits, counting repeated visits and resolving ties to true. The initial $r$ bits select the first vertex and the remaining $ck$ blocks select successive edge labels.

## Proof sketch

Fix an input $x$ and let $B \subseteq \{0,1\}^r$ be the set of bad coin strings on which $A(x; \omega)$ errs, so $\mu = |B| / 2^r \le 1/3$. The majority vote errs only if at least $t/2$ vertices of the random walk $(v_1, \dots, v_t)$ fall into $B$. Applying the expander-walk Chernoff bound with deviation $\gamma = 1/2 - \mu \ge 1/6$ and nontrivial spectral norm $\lambda \le 1/10$,

$$
\Pr\!\left[\frac{1}{t} \sum_{j=1}^{t} \mathbf{1}_B(v_j) \ge \frac{1}{2}\right] \le \exp\bigl(-\Omega((1 - \lambda) \gamma^2 t)\bigr) \le 2^{-k}
$$

for $t=ck+1$ with a sufficiently large absolute positive integer $c$ when $k\ge1$; for $k=0$ the target bound is trivial. Choosing the initial vertex $v_1$ uses $r$ uniform bits and each of the $t - 1$ steps chooses a uniform edge label using $b$ bits, for $r+bck$ random bits in total.

## Background

- [Hitting property of expander walks](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/hitting-property-of-expander-walks.md): One-sided $\mathrm{RP}$ error reduction uses the expander-walk hitting property.
- [The zig-zag expander family consists of expanders](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/is-ndlambda-graph-zigzag-family.md)
- [Chernoff bound for expander walks](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/chernoff-bound-expander-walk.md)

## Sources

- R. Impagliazzo and D. Zuckerman, "How to recycle random bits", *Proceedings of the 30th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 248–253, 1989, [https://doi.org/10.1109/SFCS.1989.63486](https://doi.org/10.1109/SFCS.1989.63486).
- S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications", *Bulletin of the American Mathematical Society* 43(4):439–561, 2006, Section 3.3.1, [https://doi.org/10.1090/S0273-0979-06-01126-8](https://doi.org/10.1090/S0273-0979-06-01126-8).
