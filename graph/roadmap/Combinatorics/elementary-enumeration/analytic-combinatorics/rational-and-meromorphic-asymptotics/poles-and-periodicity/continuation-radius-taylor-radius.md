# The continuation radius of a holomorphic function at 0 is its Taylor radius

Let $U\subseteq\mathbb C$ be an open set containing $0$, let $F\colon U\to\mathbb C$ be holomorphic, and let $a_n=F^{(n)}(0)/n!$ $(n\ge 0)$ be its Taylor coefficients at $0$. Let

$$R=\sup\{r\ge 0:\ \text{the sequence }(|a_n|\,r^n)_{n\ge 0}\text{ is bounded}\}\in[0,\infty]$$

be the radius of convergence of $\sum_{n\ge 0}a_nz^n$. For $s>0$, a holomorphic function $f$ on the disc $\{z:|z|<s\}$ represents $F$ near $0$ if $f=F$ on some neighbourhood of $0$. Define the continuation radius

$$d=\sup\{s>0:\ \text{some holomorphic function on }\{z:|z|<s\}\text{ represents }F\text{ near }0\}\in(0,\infty];$$

the set is nonempty because $U$ contains a disc about $0$, on which $F$ itself represents $F$. Then $d=R$, including the case $d=R=\infty$.

## Informally uses

- [A singularity on the circle of convergence](boundary-singularity.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [proof of Theorem IV.7, p. 244, with Theorem IV.5, p. 240, and analyticity inside the disc of convergence, §IV.2.1, p. 230; analyticity as complex differentiability, Theorem IV.1, p. 232; entire functions, §IV.3.1, p. 243](https://ac.cs.princeton.edu/home/AC.pdf).
