# Limit of the splitting laws of the uniform (PDA) model

Let $q_n^{\rm pda}$ be the splitting laws of the [uniform (PDA) model](uniform-pda-model-is-markov-branching.md), and let $c_k=\frac1{k+1}\binom{2k}k$, $k\ge0$, be the Catalan numbers.

**Theorem.** For every $i\ge1$,

$$\lim_{n\to\infty}q_n^{\rm pda}(i)=c_{i-1}4^{-i}.$$

## Remarks

The splitting laws of the uniform (PDA) model concentrate on very unbalanced splits, and the uniform splitting laws of the [Yule–Harding (ERM) model](yule-harding-erm-model-is-markov-branching.md) put more weight on balanced splits when $n$ is large. Indeed, for every $K\ge1$ the probability that one of the two subtrees at the root has at most $K$ tips has a limit as $n\to\infty$; in the PDA model this limit tends to $1$ as $K\to\infty$, and in the ERM model it is $0$ for every $K$. This is derived here and is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

With $t_n=(2n-3)!!=n!\,c_{n-1}2^{1-n}$ for $n\ge1$, the formula for the splitting laws becomes

$$q_n^{\rm pda}(i)=\frac{c_{i-1}\,c_{n-i-1}}{c_{n-1}},\qquad 1\le i\le n-1,$$

and $c_k/c_{k+1}\to\frac14$ as $k\to\infty$.

## Depends on

- [The uniform (PDA) model is Markov branching](uniform-pda-model-is-markov-branching.md)

## Proof depends on

None.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705. <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
