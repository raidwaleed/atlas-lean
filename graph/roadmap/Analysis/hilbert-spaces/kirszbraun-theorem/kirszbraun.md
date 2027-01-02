# Kirszbraun extension theorem for Hilbert spaces

Let $E$ and $F$ be real Hilbert spaces,
let $s \subseteq E$ and let $K \ge 0$. Every map $f : E \to F$ that is $K$-Lipschitz on $s$
agrees on $s$ with some map $g : E \to F$ that is $K$-Lipschitz on all of $E$.

See [Kirszbraun extension theorem](kirszbraun-general.md) for the statement in which the domain is any real inner product space, complete or not, and [Finite Kirszbraun minimax lemma](finite-kirszbraun-minimax-lemma.md) for the finite step.

## Proof sketch

If $K=0$, then $f$ is constant on $s$ and a constant map extends it. If $K>0$, division of $f$ by $K$ reduces the claim to $K=1$. Let $a\in E\setminus s$. For finitely many points $x_1,\dots,x_m$ of $s$, the finite lemma, applied in the orthogonal sum $E\oplus F$ to the points $(x_i,0)$, $(0,f(x_i))$ and $(a,0)$, shows that the closed balls of $F$ with centres $f(x_i)$ and radii $\|x_i-a\|$ have a common point. Closed balls of $F$ are weakly compact, so the balls for all $x\in s$ together have a common point, and the restriction of $f$ to $s$ extends to $s\cup\{a\}$ with the same constant when this point is the value at $a$. By Zorn's lemma, it extends to all of $E$.

## Sources

- M. D. Kirszbraun, "Über die zusammenziehende und Lipschitzsche Transformationen," *Fundamenta Mathematicae* 22:77–108, 1934, [doi:10.4064/fm-22-1-77-108](https://doi.org/10.4064/fm-22-1-77-108).
- F. A. Valentine, "A Lipschitz condition preserving extension for a vector function," *American Journal of Mathematics* 67(1):83–93, 1945, Theorem 1, [doi:10.2307/2371917](https://doi.org/10.2307/2371917).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Theorem 21.12, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
