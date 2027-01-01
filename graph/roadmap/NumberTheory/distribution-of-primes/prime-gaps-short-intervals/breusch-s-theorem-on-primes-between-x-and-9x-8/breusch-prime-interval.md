# Breusch's theorem on primes between $x$ and $9x/8$

For every real number $x \ge 48$
there is a prime $p$ with $x < p < \frac{9}{8}x$.

## Proof sketch

The proof follows Breusch's argument. For every large enough $n$ it finds a prime in $(1890n,2100n]$, that is, between $9\cdot210n$ and $10\cdot210n$ with $210=2\cdot3\cdot5\cdot7$. Here $n$ and $t$ are positive integers, and $\pi(x)$ is the number of primes $p\le x$. Let $\mu$ be the Möbius function, $c=\frac{18900}{279}+\frac{18900}{657}+\frac{18900}{963}$, and

$$
F_9(n)=\prod_{d\mid210}\binom{2100n/d}{210n/d}^{\mu(d)},\qquad
G(x)=\sum_{d\mid210}\mu(d)\bigl(\lfloor2100x/d\rfloor-\lfloor1890x/d\rfloor-\lfloor210x/d\rfloor\bigr).
$$

The names in parentheses are those of the steps in the Lean namespace `MathlibExt.NumberTheory.BreuschWanted.Internal`.

1. **Lower bound.** The bounds $n^ne^{1-n}\le n!\le n^{n+1}e^{1-n}$ (`stirling_lower`, `stirling_upper`) give $\log F_9(n)\ge48n(10\log10-9\log9)-16-48\log(2100n)$ (`logF9_lower`).
2. **Exponents of primes.** By [Legendre's formula](../../../primes-primality/divisibility-factorization/prime-powers-multiplicities-and-radicals/legendre-s-formula-for-factorials.md), the exponent of a prime $p$ in $F_9(n)$ is $\sum_{j\ge1}G(n/p^j)$ (`nu9_eq_sum_G`), and the terms with $p^j>2100n$ are zero (`G9r_vanish_of`). For $x\ge0$ the value $G(x)$ depends only on $\lfloor18900x\rfloor$ modulo $18900$. So a finite check gives $G(x)\le3$ (`G9r_le3`) and shows for $x\ge\frac1{1890}$ that $G(x)\ge1$, $G(x)\ge2$ and $G(x)\ge3$ need $x\ge\frac{279}{18900}$, $x\ge\frac{657}{18900}$ and $x\ge\frac{963}{18900}$ (`G9r_level1`, `G9r_level2`, `G9r_level3`).
3. **Primorials.** The product of the primes $p\le x$ is at most $3.4^x$ for every real $x\ge0$ (`theta34_real`). Every prime in $(t,6t]$ divides $M(t)=\frac{(6t)!}{(3t)!\,(2t)!\,t!}$ (`vp_M34`), and $M(t)\le3.4^{5t-5}$ for $t\ge23$ (`M34_bound`). So the bound for an integer $m\ge133$ follows from the one for $t=\lfloor\frac{m+5}6\rfloor$ (`theta_le_M34`). The integers below $133$ are covered by nine intervals $[a,b]$. For each, the product of the primes up to its right end $b$ is checked to be at most $3.4^a$, the power for its left end, which gives the bound everywhere between the two (`theta34_base`).
4. **Upper bound.** Suppose that no prime lies in $(1890n,2100n]$. A prime with $p^2>2100n$ has the exponent $G(n/p)$ in $F_9(n)$ (`nu9_eq_single`), so by steps 2 and 3 these primes contribute at most $c\,n\log3.4$ to $\log F_9(n)$ (`U9_B_le`). Every other prime contributes at most $3\log(2100n)$ (`U9_Cterm_le`), and there are at most $\sqrt{2100n}/3$ of them, because $\pi(x)\le x/3$ for $x\ge36$ (`pi_third`). Together, $\log F_9(n)\le c\,n\log3.4+\sqrt{2100n}\,\log(2100n)$ (`logF9_upper`).
5. **Large $x$.** The main terms of the two bounds differ by more than $13n$, because $48(10\log10-9\log9)-c\log3.4>13$ (`T03c_eqmain_margin`). For $n\ge4762$ the other terms are smaller than $13n$ (`gap_pos`), so the bounds contradict each other (`main_contra`), and there is a prime $p$ in $(1890n,2100n]$. Since $2100n$ is composite, $p<2100n$. For $x\ge\frac{5600\cdot4762}{3}$ there is an $n\ge4762$ with $\frac{5600n}{3}\le x\le1890n$ (`overlap`), and then $x\le1890n<p<2100n\le\frac98x$ (`analytic_at_X`).
6. **Small $x$.** For $53\le x<9820997$ the prime comes from a chain of 111 primes from $53$ to $9820997$, each less than $\frac98$ times the one before it (`chain`, `chain_cover`). For $48\le x<53$ it is $53$.

## Sources

- R. Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates*, Math. Z. 34 (1932), 505–526, conclusion on p. 515.
