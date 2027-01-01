# Wall's theorem on normal numbers and rational numbers

Let $b \ge 2$ be an integer, and let $x$ be a real number that is [normal](is-normal-in-base.md) in base $b$. Then for all rational numbers $q$ and $r$ with $q \ne 0$ the number $q x + r$ is normal in base $b$.

## Expansion

Write $e(t) = e^{2 \pi i t}$. By the theorem on normality and uniform distribution and by Weyl's criterion, a real number $y$ is normal in base $b$ if and only if for every integer $h \ne 0$ the means $\frac{1}{N} \sum_{n < N} e(h b^n y)$ tend to $0$. If $x$ is normal and $a \ne 0$ and $c$ are integers, then $a x + c$ is normal, because $e(h b^n (ax + c)) = e(ha\, b^n x)$. Write $q = a/m$ and $r = c/m$ with integers $a$, $c$ and $m \ge 1$. It remains to show that $y = (ax + c)/m$ is normal, where $my$ is known to be normal.

Let $h \ne 0$ and $M \ge 1$ be integers, and let $F(t) = \frac{1}{M} \sum_{j=0}^{M-1} e(h b^j t)$. The means of $F(b^n y)$ and of $e(h b^n y)$ over $0 \le n < N$ differ by at most $2M/N$. By the Cauchy–Schwarz inequality the square of the absolute value of the first mean is at most the mean of $|F(b^n y)|^2$, and so at most the mean of $G(b^n y)$, where $G(t) = \sum_{i=0}^{m-1} |F(t + i/m)|^2$. The function $G$ is a finite linear combination of functions $e(lt)$ with integers $l$, and since $G(t + 1/m) = G(t)$, only multiples $l = mk$ of $m$ occur. For $k \ne 0$ the means of $e(mk\, b^n y) = e(k\, b^n (my))$ tend to $0$, because $my$ is normal. So the means of $G(b^n y)$ tend to the integral of $G$ over $[0, 1]$, which is $m/M$. Hence the upper limit of the absolute values of the means of $e(h b^n y)$ is at most $\sqrt{m/M}$ for every $M \ge 1$, so it is $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Wall's thesis, or in the book of Kuipers and Niederreiter, for the theorem on rational multiples and translates of a normal number, compare the statement with it and give the place.

## Depends on

- [Normal numbers](is-normal-in-base.md)

## Proof depends on

- [Normality and uniform distribution modulo one](normality-and-uniform-distribution.md)
- [Weyl's equidistribution criterion](../weyl-criterion.md)

## Related topics

- [Absolutely normal numbers](is-absolutely-normal.md)

## Sources

- D. D. Wall, *Normal Numbers*, Ph.D. thesis, University of California, Berkeley, 1949 (not read; unverified).
- L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, John Wiley & Sons, 1974 (not read; unverified).
