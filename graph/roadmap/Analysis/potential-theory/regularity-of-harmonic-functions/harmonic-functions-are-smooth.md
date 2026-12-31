# Harmonic functions are smooth

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be an open set and let $u \in C^2(\Omega)$ satisfy $\Delta u = 0$
on $\Omega$. Then $u \in C^\infty(\Omega)$.

## Proof sketch

$u$ has the [mean-value property](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md) on balls (the source proves the sphere averages by the same computation). [Continuous functions with the mean-value property are smooth and harmonic](mean-value-property-implies-smooth-and-harmonic.md).

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California, San Diego (2003), Corollary 43.15 (smoothness of harmonic functions), §43.1, p. 908, [author's copy, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
- J. K. Hunter, *Notes on Partial Differential Equations*, lecture notes, University of California, Davis (revised 2014), §2.1, p. 21, the remark after Theorem 2.2 that Theorems 2.1 and 2.2 make every $C^2$ harmonic function $C^\infty$.
