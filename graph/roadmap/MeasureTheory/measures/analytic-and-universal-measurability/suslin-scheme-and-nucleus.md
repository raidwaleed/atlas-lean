# Suslin schemes and their nuclei

Let $X$ be a set and let $\mathcal P$ be a collection of subsets of $X$. Write $\Sigma$ for the set of all nonempty finite sequences of positive integers and $\mathcal N = \mathbb N_{>0}^{\mathbb N_{>0}}$ for the set of all infinite sequences of positive integers. For $s = (\sigma_1, \dots, \sigma_n) \in \Sigma$ and $z = (\zeta_1, \zeta_2, \dots) \in \mathcal N$, write $s < z$ when $\sigma_j = \zeta_j$ for every $1 \le j \le n$. A *Suslin scheme* for $\mathcal P$ is a map $S : \Sigma \to \mathcal P$. Its *nucleus* is the subset

$$N(S) = \bigcup_{z \in \mathcal N} \ \bigcap_{s \in \Sigma,\ s < z} S(s)$$

of $X$.

See [The Suslin operation](suslin-operation.md) for the collection $\mathcal S(\mathcal P)$ of all nuclei.

## Remarks

The source's claims beyond the statement above. For $z = (\zeta_1, \zeta_2, \dots) \in \mathcal N$ the sequences $s \in \Sigma$ with $s < z$ are the initial segments $(\zeta_1, \dots, \zeta_n)$ with $n \ge 1$, so the nucleus is also

$$N(S) = \bigcup_{(\sigma_1, \sigma_2, \dots) \in \mathcal N} \ \bigcap_{n=1}^{\infty} S(\sigma_1, \dots, \sigma_n).$$

The source takes $\mathcal P$ to be nonempty. These remarks are not part of the formal statement.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15, Equation (69), p. 157.
