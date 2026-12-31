# Borel–Bernstein theorem for partial quotients of regular continued fractions

For an irrational real number $x$ let $x = [a_0(x); a_1(x), a_2(x), \dots]$ be its regular continued fraction. Let $\varphi(1), \varphi(2), \dots$ be positive real numbers, and let $E$ be the set of irrational $x$ such that $a_n(x) \ge \varphi(n)$ for infinitely many $n$.

- If $\sum_{n \ge 1} 1/\varphi(n) < \infty$, then $E$ has Lebesgue measure $0$.
- If $\sum_{n \ge 1} 1/\varphi(n) = \infty$, then almost every real number, with respect to Lebesgue measure, is in $E$.

The sequence $\varphi$ need not be monotone.

## Expansion

It is enough to take $x$ in $(0, 1)$. Fix the first $n$ digits, let $q$ and $q'$ be the denominators of the last two convergents that they determine, and put $s = q'/q \in [0, 1]$. For an integer $m \ge 1$, the part of this cylinder on which the next digit is at least $m$ has relative length $(1 + s)/(m + s)$, which lies between $1/m$ and $2/m$. The upper bound and the first Borel–Cantelli lemma give the case of convergence. The lower bound shows that the measure of the set on which $a_n < \varphi(n)$ for all $n$ from $N$ to $M$ is at most a product of factors $1 - \min(1, 1/(2\varphi(n)))$, and this product tends to $0$ as $M \to \infty$ if the series diverges. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Khinchin's book for the theorem on partial quotients that exceed a given sequence infinitely often, compare the statement with it, the inequality between $a_n$ and $\varphi(n)$ included, and give the place.

## Depends on

- [Fundamental interval of a string](../part-01/gauss-kuzmin-masses-of-continued-fraction-string/cf-cylinder.md), for the digits of the continued fraction

## Proof depends on

- [The inverse Gauss branch for a digit word](../../../Dynamics/low-dimensional-dynamics/ordinary-gauss-map/gauss-word-inverse.md), for the points of a cylinder
- [First Borel–Cantelli lemma for outer measures](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- A. Ya. Khinchin, *Continued Fractions*, University of Chicago Press, 1964 (not read; unverified).
- F. Bernstein, "Über eine Anwendung der Mengenlehre auf ein aus der Theorie der säkularen Störungen herrührendes Problem", *Mathematische Annalen* 71 (1911), 417–439 (not read; unverified).
