# Inverting a random function on a uniform target

Draw a length-preserving function $f$ on finite bitstrings by choosing each $f(x)$ independently and uniformly among strings of length $|x|$. With probability one over $f$, for every probabilistic polynomial-time oracle Turing machine $T$ there is a polynomial $p$ such that for every input length $n$,

$$\Pr_{Y,r}\bigl[f(T^f(Y;r))=Y\bigr]\le p(n)/2^n.$$

Here $T$ has forward access to $f$, $Y$ is uniform on the $n$-bit strings, and $r$ is the machine’s independent random tape. The probability inside the bound holds $f$ fixed. The target is drawn uniformly, not by applying $f$ to a uniform input.

## Sources

- S. Rudich, [*Limits on the Provable Consequences of One-way Functions*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/Archive/CSD-88-468.pdf), PhD dissertation, University of California, Berkeley, 1988, §6.1 (p. 10) for the distribution and access to the function; §6.2, Lemmas 6.1–6.3 and Theorem 6.1 (pp. 10–12), including the inversion experiment just before Lemma 6.3.
