# Borel's theorem on normal numbers

There is a set $E \subset \mathbb{R}$ of Lebesgue measure zero such that every real number $x \notin E$ is [normal](is-normal-in-base.md) in every integer base $b \ge 2$, that is, [absolutely normal](is-absolutely-normal.md).

## Expansion

By the theorem on normality and uniform distribution and by Weyl's criterion, $x$ is normal in base $b$ if for every integer $h \ne 0$ the means $S_N(x) = \frac{1}{N} \sum_{n=0}^{N-1} e^{2 \pi i h b^n x}$ tend to $0$ as $N \to \infty$. Fix $b$ and $h$. The integers $h b^n$ with $n \ge 0$ are different, so the integral of $|S_N|^2$ over $[0, 1]$ is $1/N$. The sum of these integrals over the squares $N = k^2$ with $k \ge 1$ is finite, so $S_{k^2}(x)$ tends to $0$ as $k \to \infty$ for almost every $x \in [0, 1]$. If $k^2 \le N < (k+1)^2$, then $|S_N(x)| \le |S_{k^2}(x)| + 2/k$, so $S_N(x)$ tends to $0$ for these $x$. Since $S_N$ has period $1$, this holds for almost every real $x$. The pairs $(b, h)$ are countably many, and the union of countably many sets of measure zero has measure zero. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Borel's article for the theorem on the digits of almost all numbers, compare the statement with it, in particular the definition of a normal number and the bases, and give the place.

## Depends on

- [Normal numbers](is-normal-in-base.md)
- [Absolutely normal numbers](is-absolutely-normal.md)

## Proof depends on

- [Normality and uniform distribution modulo one](normality-and-uniform-distribution.md)
- [Weyl's equidistribution criterion](../weyl-criterion.md)

## Related topics

- [Ae tendsto binary Word Frequency](borel-normality-in-base-two/ae-tendsto-binary-word-frequency.md), for binary sequences
- [Exists is Normal In Base two](borel-normality-in-base-two/exists-is-normal-in-base-two.md)

## Sources

- É. Borel, "Les probabilités dénombrables et leurs applications arithmétiques", *Rendiconti del Circolo Matematico di Palermo* 27 (1909), 247–271 (not read; unverified).
