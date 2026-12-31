# Interval families for multiscale moment-curve decoupling

Let $n\ge 2$ be an integer, put $M_n=n!$, and fix an integer $K\ge 2M_n$.
In the parameter domain $[0,1]$ of the [moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md),
choose $M_n$ intervals

$$
I_i=\left[\frac{a_i}{K},\frac{a_i+1}{K}\right],\qquad 1\le i\le M_n,
$$

where $a_i\in\{0,\ldots,K-1\}$ and $|a_i-a_j|\ge 2$ whenever $i\ne j$.

Let $0<\delta\le 1$ and let $q$ be a real number with $\delta^q\le 1/K$. The remaining data
are sets $\mathcal J_{i,q}$, for $1\le i\le M_n$, of subintervals of $I_i$ of length $\delta^q$.
They are given by one of two options, the same for every $i$:

- **Equal subdivision.** The number $N=1/(K\delta^q)$ is a positive integer, and
  $\mathcal J_{i,q}$ consists of the $N$ consecutive closed intervals of length $\delta^q$ starting
  at the left endpoint of $I_i$, with successive intervals sharing an endpoint.
- **Cover.** The set $\mathcal J_{i,q}$ consists of intervals $J\subseteq I_i$ of length
  $\delta^q$, closed or not. Each point of $I_i$ belongs to at least one and at most $B$ members of
  $\mathcal J_{i,q}$, for an integer $B$ that depends neither on $i$ nor on the point.

If $1/(K\delta^q)$ is not an integer, only the second option is possible.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, [*Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n2-p07-p.pdf), Ann. of Math. 184(2) (2016), 633–682, §1, p. 635, (2) and the interval-sum conventions after Theorem 1.2; §6, Lemma 6.3, p. 641 ($M_n$); §8, p. 656, choice of $I_i$ and indices in the display defining $D_t$.
