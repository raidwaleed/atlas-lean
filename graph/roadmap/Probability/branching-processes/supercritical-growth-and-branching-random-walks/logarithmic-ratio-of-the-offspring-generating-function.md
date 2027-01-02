# Logarithmic ratio of the offspring generating function near 1

Let $\nu$ be a probability law on $\mathbb N$ with
[generating function](../../characteristic-functions/probability-generating-functions/pgf.md)
$f(s)=\sum_{k\ge0}\nu(\{k\})\,s^k$ for $0\le s\le1$ and [mean offspring number](../galton-watson-process/mean.md)
$m=\sum_{k\ge0}k\,\nu(\{k\})$, and suppose that $1<m<\infty$. Then

$$\lim_{s\uparrow1}\frac{\log f(s)}{\log s}=m .$$

See [The Seneta–Heyde theorem](seneta-heyde-theorem.md) for a theorem whose proof uses this limit.

## Remarks

For every $0<s<1$ both $\log s$ and $\log f(s)$ are negative real numbers, so the ratio is a
positive real number. Indeed $m>0$ gives some $k\ge1$ with $\nu(\{k\})>0$; hence
$0<\nu(\{k\})s^k\le f(s)$, and $f(s)<1$ because $s^k<1$ for this $k$. This is not part of the
formal statement.

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1: the limit, by l'Hôpital's rule, in the proof of the Seneta–Heyde theorem (p. 138); equation (5.3), $f'(1)=m$ (the left derivative; p. 135); Exercise 5.1, $\lim_{s\uparrow1}f'(s)=m$ (p. 136).
