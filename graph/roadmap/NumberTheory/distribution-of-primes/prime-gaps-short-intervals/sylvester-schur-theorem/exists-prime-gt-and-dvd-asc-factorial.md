# Sylvester–Schur theorem

Let $n$ and $k$ be natural numbers with $0 < k < n$. Then some
prime $p > k$ divides the product $n(n+1)\cdots(n+k-1)$ of the $k$ consecutive integers starting
at $n$.

## Remarks

The theorem has an equivalent binomial form, as in Erdős's 1934 proof: for $1\le k<n$, the binomial coefficient $\binom{n+k-1}{k}$ has a prime factor $p>k$ (`Nat.SylvesterSchur.Internal.erdos_choose_prime_factor_gt`, called the Erdős key lemma). Two pages connect the forms: [Large prime divisors of a block term divide the binomial coefficient](sylvester-schur-binomial-and-consecutive-forms/prime-dvd-choose-of-dvd-consecutive.md) and [From a large prime divisor of the binomial coefficient to one in the block](sylvester-schur-binomial-and-consecutive-forms/consecutive-of-exists-prime-dvd-choose.md).

## Proof sketch

Put $N=n+k-1$. Write $\pi(m)$ for the number of primes $p\le m$ and $m\#$ for their product. The product of the $k$ integers is $k!\binom Nk$, so it is enough to find a prime $p>k$ that divides $\binom Nk$. The names in parentheses are those of the steps in the Lean namespace `Nat.SylvesterSchur.Internal`.

1. **Easy cases.** For $k=1$ any prime factor of $n$ will do. For $n=k+1$ and $n=k+2$ Bertrand's postulate puts a prime above $k$ among the $k$ integers. The cases $2\le k\le6$ have [pages of their own](conditional-sylvester-schur-consequences/README.md).
2. **Upper bounds.** If $\binom Nk$ has no prime factor above $k$, then $\binom Nk\le N^{\pi(k)}$ ([prime-counting bound](binomial-factorization-bounds-for-sylvester-schu/choose-le-top-pow-prime-counting-of-no-l.md)) and $\binom Nk\le k\#\prod_{i=2}^{L}\lfloor N^{1/i}\rfloor\#$ with $L=\lfloor\log_2N\rfloor$ ([Erdős layer bound](binomial-factorization-bounds-for-sylvester-schu/choose-le-prod-erdos-layers-of-no-large.md)). For $N\ge6$ the factor $k\#$ can be replaced by $\lfloor N/3\rfloor\#$ ([one-third first layer](binomial-factorization-bounds-for-sylvester-schu/choose-le-prod-erdos-div-three-layers-of.md)).
3. **Lower bounds.** As each of the $k$ integers is at least $n$, one has $n^k\le k!\binom Nk$. For $N=2k+i$ with $k\ge4$ and $0\le i\le k$, one has $3^i4^k<k\,2^i\binom Nk$ (`choose_offset_lower_bound`). The case $i=k$ says that $\frac{6^k}k<\binom{3k}k$, and by [scaled monotonicity](erd-s-layer-products-for-sylvester-schur/pow-mul-choose-le-pow-mul-choose.md) this gives $\frac1k\left(\frac{2N}k\right)^k<\binom Nk$ for $N\ge3k$.
4. **$k\ge945$.** If $n>k^2$, one of the integers has a prime factor above $k$ ([quadratic starts](conditional-sylvester-schur-consequences/consecutive-of-quadratic-start.md)). If $n\le k^2$, a layer bound of step 2 lies below a lower bound of step 3, so $\binom Nk$ has a prime factor above $k$. For $N=2k+i$ with $i<k$, the layer bound $P$ with $\lfloor N/3\rfloor\#$ satisfies $k\,2^iP<3^i4^k$ (`second_residual_large_central_offset_bound`). For $N\ge3k$, the layer bound with $k\#$ is at most $4^{k+\lfloor\sqrt N\rfloor+\lfloor N^{1/3}\rfloor L}$ ([three-layer power-of-four bound](power-of-four-bounds-for-sylvester-schur/erdos-layers-le-four-pow-three-layers.md)), and that is less than $\frac1k\left(\frac{2N}k\right)^k$ (`first_residual_large_scaled_ternary_bound`).
5. **$7\le k<945$ and $n\ge k+3$.** If $n\ge1291$, or if $k<38$ and $n\ge100$, then $k!\,N^{\pi(k)}<n^k$ (`second_residual_mid_primeCounting_lt_start_pow`, `second_residual_tiny_primeCounting_lt_start_pow`). So $N^{\pi(k)}<\binom Nk$ by step 3, and $\binom Nk$ has a prime factor above $k$ by step 2. For smaller $n$, a table of prime gaps gives a prime above $k$ that divides one of the integers (`second_residual_mid_has_large_prime_factor`, `second_residual_tiny_has_large_prime_factor`).

The Lean proof tries other criteria first. One of them counts: if none of the $k$ integers had a prime factor above $k$, they would be $k$ distinct positive integers up to $N$ whose prime factors are all at most $k$, but there are at most $2^{\pi(k)}\lfloor\sqrt N\rfloor$ such integers. So $2^{\pi(k)}\lfloor\sqrt N\rfloor<k$ is enough (`exists_prime_dvd_choose_of_smooth_count_bound`).

## Sources

- P. Erdős, [*A theorem of Sylvester and Schur*](https://doi.org/10.1112/jlms/s1-9.4.282), J. London Math. Soc. 9 (1934), 282–288 (not read; unverified).
