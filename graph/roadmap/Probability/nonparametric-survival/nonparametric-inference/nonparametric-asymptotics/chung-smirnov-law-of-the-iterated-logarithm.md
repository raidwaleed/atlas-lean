# Chung–Smirnov law of the iterated logarithm for the empirical distribution function

Let $X_1, X_2, \dots$ be independent real random variables on a probability space with one common distribution function $F$, so that $F(x) = P(X_i \le x)$ for every $i \ge 1$ and every real $x$. For $n \ge 1$ let $F_n(x) = \#\{i \le n : X_i \le x\}/n$ be the [empirical distribution function](../../glivenko-cantelli-theorem/emp-cdf.md) of $X_1, \dots, X_n$, and let

$$
D_n = \sup_{x \in \mathbb{R}} |F_n(x) - F(x)| .
$$

This is also the supremum over the rational numbers $x$, so $D_n$ is a random variable. Then almost surely

$$
\limsup_{n \to \infty} \sqrt{\frac{n}{2 \log\log n}} \; D_n = \sup_{x \in \mathbb{R}} \sqrt{F(x)\,(1 - F(x))} ,
$$

where $\log$ is the natural logarithm and $n$ runs through the integers $n \ge 3$, for which $\log\log n > 0$.

In particular, the upper limit is almost surely at most $1/2$, and it is almost surely equal to $1/2$ if $F$ is continuous.

## Remarks

See [Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant](../../glivenko-cantelli-theorem/measure-exists-abs-empirical-cdf-sub-gt.md) for a bound, for every sample size, on the probability that the largest deviation of the empirical distribution function exceeds a given positive number.

## Expansion

Write $b_n = \sqrt{2n \log\log n}$ for $n \ge 3$, $S_n(x) = \sum_{i=1}^n (\mathbf{1}\{X_i \le x\} - F(x))$ and $\|S_n\| = \sup_{x \in \mathbb{R}} |S_n(x)| = n D_n$. The claim is that $\limsup_n \|S_n\|/b_n$ is almost surely equal to $\sigma = \sup_x \sqrt{F(x)(1 - F(x))}$.

*Pointwise limits and the lower bound.* If $0 < F(x) < 1$, the law of the iterated logarithm for the variables $(\mathbf{1}\{X_i \le x\} - F(x))/\sqrt{F(x)(1 - F(x))}$ gives $\limsup_n |S_n(x)|/b_n = \sqrt{F(x)(1 - F(x))}$ almost surely. If $F(x)$ is $0$ or $1$, then $S_n(x) = 0$ almost surely for every $n$, and the same formula holds. Use it for a sequence of points $x$ along which $\sqrt{F(x)(1 - F(x))}$ tends to $\sigma$.

*A maximal inequality.* Let $n \ge 1$. The Dvoretzky–Kiefer–Wolfowitz inequality gives $P(\|S_m\| > u) \le 2 e^{-2u^2/m} \le 2 e^{-2u^2/n}$ for $1 \le m \le n$ and $u > 0$, and for $u = \sqrt{n \log 2}$ the last bound is $1/2$. For $1 \le j < n$ the process $S_n - S_j$ is independent of $X_1, \dots, X_j$ and has the law of $S_{n-j}$. Take the first $j \le n$ with $\|S_j\| > a + \sqrt{n \log 2}$, where $a > 0$; given this $j$, the inequality $\|S_n - S_j\| \le \sqrt{n \log 2}$ has probability at least $1/2$ (for $j = n$ the difference is $0$), and it implies $\|S_n\| > a$. Hence

$$
P\Bigl(\max_{1 \le j \le n} \|S_j\| > a + \sqrt{n \log 2}\Bigr) \le 2\,P(\|S_n\| > a) \le 4 e^{-2a^2/n} .
$$

*The upper bound $1/2$, for every $F$.* Let $c > 1/2$ and $\theta > 1$, and let $n_k$ be the least integer with $n_k \ge \theta^k$. For large $k$, the maximal inequality with $n = n_k$ and $a = c\,b_{n_k}$ has the right-hand side $4(\log n_k)^{-4c^2} \le 4(k \log\theta)^{-4c^2}$, which is summable since $4c^2 > 1$. By the first Borel–Cantelli lemma, almost surely $\|S_n\| \le c\,b_{n_k} + \sqrt{n_k \log 2}$ for all large $k$ and all $n$ with $n_{k-1} < n \le n_k$. Since $b_n$ increases with $n$, $b_{n_k}/b_{n_{k-1}} \to \sqrt\theta$ and $\sqrt{n_k}/b_{n_{k-1}} \to 0$, this gives $\limsup_n \|S_n\|/b_n \le c\sqrt\theta$ almost surely. Let $\theta$ decrease to $1$ and $c$ decrease to $1/2$ along sequences.

*The upper bound $\sigma$.* The claim depends only on the joint law of the sequence. So one may take $X_i = Q(U_i)$, where $U_1, U_2, \dots$ are independent and uniform on $(0, 1)$ and $Q(u) = \inf\{x : u \le F(x)\}$; then $Q(u) \le x$ exactly when $u \le F(x)$, and $S_n(x) = T_n(F(x))$ with $T_n(t) = \sum_{i=1}^n (\mathbf{1}\{U_i \le t\} - t)$ for $0 \le t \le 1$.

Let $m \ge 2$ be an integer, let $J_l = ((l-1)/m,\, l/m]$ for $l = 1, \dots, m$, and let $N = N_{n,l}$ be the number of $i \le n$ with $U_i \in J_l$. The successive variables $U_i$ that fall into $J_l$, moved to $(0, 1]$ by the increasing affine bijection $J_l \to (0, 1]$, are again independent and uniform. Let $T'_N$ be the process that is formed from the first $N$ of them as $T_n$ is formed from $U_1, \dots, U_n$. For $t = (l - 1 + s)/m$ with $0 < s \le 1$,

$$
T_n(t) - T_n\bigl(\tfrac{l-1}{m}\bigr) = T'_N(s) + s\,\bigl(N - \tfrac{n}{m}\bigr) .
$$

Almost surely $N/n \to 1/m$ by the strong law of large numbers. So the bound $1/2$, applied to the uniform distribution, gives $\limsup_n \sup_s |T'_N(s)|/b_n \le \frac12 m^{-1/2}$, and the law of the iterated logarithm for the indicators of $\{U_i \in J_l\}$ gives $\limsup_n |N - n/m|/b_n \le m^{-1/2}$. Two values of $T_n$ at points of the same $J_l$ therefore differ by at most $(3m^{-1/2} + \varepsilon)\,b_n$ for all large $n$, almost surely for each $\varepsilon > 0$.

For each $l$ for which $J_l$ contains a value of $F$, choose a point $x_l$ with $F(x_l) \in J_l$. Each value of $F$ is $0$, where $T_n$ vanishes, or lies in one of these $J_l$. With the pointwise limits at the finitely many points $x_l$ this gives $\limsup_n \|S_n\|/b_n \le \sigma + 3m^{-1/2}$ almost surely. Let $m \to \infty$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Shorack and Wellner's book for the law of the iterated logarithm for the supremum of the empirical process, compare the statement with it, in particular for distribution functions that are not continuous, and give the place.

## Depends on

- [Empirical distribution function of a finite sample](../../glivenko-cantelli-theorem/emp-cdf.md)

## Proof depends on

- [The uniform deviation of an empirical distribution function is a supremum over the rationals](../../glivenko-cantelli-theorem/uniform-deviation-eq-i-sup-rat.md)
- [Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant](../../glivenko-cantelli-theorem/measure-exists-abs-empirical-cdf-sub-gt.md)
- [Law of the iterated logarithm](../../../laws-of-large-numbers/law-of-the-iterated-logarithm/law-of-the-iterated-logarithm.md)
- [First Borel–Cantelli lemma for outer measures](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Strong law for pairwise independent variables with bounded second moments](../../../laws-of-large-numbers/strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)
- [The quantile function as a generalized inverse of the cdf](../../../distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)

## Sources

- K. L. Chung, "An estimate concerning the Kolmogoroff limit distribution", *Transactions of the American Mathematical Society* 67 (1949), 36–50 (not read; unverified).
- G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, Wiley, 1986 (not read; unverified).
