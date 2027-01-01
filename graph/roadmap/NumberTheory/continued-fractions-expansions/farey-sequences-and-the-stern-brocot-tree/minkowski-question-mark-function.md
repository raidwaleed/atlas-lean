# Minkowski's question mark function

There is exactly one nondecreasing function $? \colon [0, 1] \to [0, 1]$ with $?(0) = 0$, $?(1) = 1$ and

$$?\Bigl( \frac{a + c}{b + d} \Bigr) = \frac12 \Bigl( ?\Bigl( \frac{a}{b} \Bigr) + ?\Bigl( \frac{c}{d} \Bigr) \Bigr)$$

for all integers $a, c \ge 0$ and $b, d \ge 1$ with $0 \le a/b < c/d \le 1$ and $bc - ad = 1$. The ends are written as $0 = 0/1$ and $1 = 1/1$; as $bc - ad = 1$, both fractions are in lowest terms.

This function is continuous and strictly increasing, and it is singular: for almost every $x \in [0, 1]$, with respect to Lebesgue measure, it is differentiable at $x$ with derivative $0$.

## Expansion

Start with the interval from $0/1$ to $1/1$ and divide each interval again and again at the mediant of its ends. This gives $2^m$ intervals at level $m$; for each of them the ends $a/b < c/d$ satisfy $bc - ad = 1$, and every pair of fractions in $[0, 1]$ with this property occurs as the ends of exactly one interval at exactly one level. Indeed, unless the pair is $0/1$, $1/1$, subtract the numerator and the denominator of the end with the smaller denominator from those of the other end; this gives the only possible parent pair in $[0, 1]$, and the sum of the denominators decreases. Every rational number in $[0, 1]$ is an end of one of these intervals, so the conditions fix the values at all rational numbers in $[0, 1]$; over an interval of level $m$ the function grows by $2^{-m}$. As the ends are dense and the increments tend to $0$, there is exactly one nondecreasing extension, and it is continuous and strictly increasing. A nondecreasing function is differentiable almost everywhere, and the rational numbers form a set of measure $0$. Let $x$ be irrational and let the derivative at $x$ exist and be equal to $L > 0$. For the interval of level $m$ that contains $x$, with the denominators $b_m$ and $d_m$ of its ends, the quotient $2^{-m} b_m d_m$ of increment and length tends to $L$. So $b_{m+1} d_{m+1} / (b_m d_m)$ tends to $2$, and as one of the two denominators is replaced by $b_m + d_m$, this forces $d_m / b_m$ to tend to $1$. But then $d_{m+1}/b_{m+1}$ is close to $1/2$ or to $2$ for large $m$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Salem's article for the definition of the function and for the proof that it is singular, compare the statement with it, in particular whether the function is defined by mediants or by continued fractions, and give the place.

## Depends on

- [Mediant](farey-sequences/mediant.md)

## Proof depends on

- [Stern–Brocot tree: labels, order and paths](../part-01/mallows-representation-of-irrational-numbers/stern-brocot-tree-label-unique-order-pat.md)
- [Lebesgue's theorem: a non-decreasing function on the real line is differentiable almost everywhere](../../../Analysis/real-functions/differential-calculus/almost-everywhere-differentiability/monotone-differentiable-almost-everywhere.md)

## Sources

- H. Minkowski, “Zur Geometrie der Zahlen”, in: *Verhandlungen des III. Internationalen Mathematiker-Kongresses in Heidelberg*, Teubner, 1905 (not read; unverified).
- R. Salem, "On some singular monotonic functions which are strictly increasing", *Transactions of the American Mathematical Society* 53 (1943), 427–439 (not read; unverified).
