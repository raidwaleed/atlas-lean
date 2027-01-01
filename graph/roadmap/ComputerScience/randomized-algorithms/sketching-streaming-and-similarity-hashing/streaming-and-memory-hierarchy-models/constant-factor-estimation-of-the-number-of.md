# Constant-factor estimation of the number of distinct elements

Let $x_1, \dots, x_m$ be a nonempty stream of elements of $\{1, \dots, n\}$, $n \ge 2$, and let $F_0 \ge 1$ be the number of distinct elements, the number of values with positive frequency. For every $c > 2$ there is a one-pass streaming algorithm that uses $O(\log n)$ bits and outputs an estimate $Y$ with $\Pr[Y/F_0 \notin [1/c, c]] \le 2/c$. The algorithm takes $d$ the least integer with $2^d > n$, identifies $\{1, \dots, n\}$ with elements of $\mathrm{GF}(2^d)$ by the binary expansion, writing each field element in a fixed polynomial basis as a $d$-bit string, picks uniformly random $a, b \in \mathrm{GF}(2^d)$ and the hash $h(x) = ax + b$, lets $r(z)$ be the number of trailing zero bits of the $d$-bit string of $z$ with $r(0) = d$, keeps $R = \max_i r(h(x_i))$, and outputs $Y = 2^R$.

The bound $2/c$ is the claim of Alon, Matias and Szegedy (Proposition 2.3). The existence of an estimator with these guarantees, with the random bits counted in the space, is stated in [Logarithmic-space constant-factor estimation of the number of distinct elements](logarithmic-space-estimation-of-the-number-of-distinct-elements.md).

## Depends on

- [Frequency of an element in a stream](../frequency-moments-of-data-streams/freq.md)

## Expansion

- Check the constant $2/c$ against the proof of Proposition 2.3. Derived here: the values $h(x)$ of distinct elements are uniform and pairwise independent, so for $0 \le j \le d$ the number $Z_j$ of distinct elements with $r(h(x)) \ge j$ has mean $F_0/2^j$ and variance at most $F_0/2^j$. Let $j$ be the least integer with $2^j \gt cF_0$. If $j \gt d$, then $Y \le 2^d \le cF_0$. Otherwise $Y \gt cF_0$ means $Z_j \ge 1$, and Markov's inequality gives $\Pr[Y \gt cF_0] \le F_0/2^j \lt 1/c$. If $F_0 \le c$, then $Y \ge 1 \ge F_0/c$. If $F_0 \gt c$, let $j$ be the least integer with $2^j \ge F_0/c$; then $j \ge 1$ and $2^j \lt 2F_0/c \lt F_0 \lt 2^d$. Here $Y \lt F_0/c$ implies $Z_j = 0$, and Chebyshev's inequality gives $\Pr[Y \lt F_0/c] \le 2^j/F_0 \lt 2/c$. So the failure probability is less than $3/c$.

## Sources

- N. Alon, Y. Matias and M. Szegedy, "The space complexity of approximating the frequency moments", *Journal of Computer and System Sciences* 58(1):137–147, 1999, Proposition 2.3 (not read; unverified)
