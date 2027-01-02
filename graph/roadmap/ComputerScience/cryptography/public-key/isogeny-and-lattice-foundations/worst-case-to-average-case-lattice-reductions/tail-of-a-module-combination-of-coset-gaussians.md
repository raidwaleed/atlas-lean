# Tail of a module combination of independent Gaussians on cosets

Let $M$ be a [module lattice](cyclotomic-module-lattice.md) of rank $d$ over the ring of integers $R$ of a cyclotomic field of degree $n$, in the real space $V$ of dimension $N=nd$ of the canonical embedding, with its Euclidean norm. For $r\in R$ and $y\in V$ let $ry$ be the vector with the coordinates $\sigma(r)\,y_{j,\sigma}$; on $M$ this is the product of the module. For $z=(z_1,\dots,z_m)\in R^m$ put $\|z\|=\bigl(\sum_{i=1}^m\sum_\sigma|\sigma(z_i)|^2\bigr)^{1/2}$.

Let $q\ge1$ be an integer, $0<\varepsilon<1$ and $s\ge\eta_\varepsilon(qM)$, the [smoothing parameter](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md) of the lattice $qM$. Let $c_1,\dots,c_m\in V$, and let $Y_1,\dots,Y_m$ be independent random vectors such that $Y_i$ has values in $qM+c_i$ and $\Pr[Y_i=y]$ is proportional to $e^{-\pi\|y\|^2/s^2}$. Then for every $z\in R^m$ and every $t>0$

$$
\Pr\Bigl[\Bigl\|\sum_{i=1}^mz_iY_i\Bigr\|>t\sqrt N\,s\,\|z\|\Bigr]\le2N\Bigl(\frac{1+\varepsilon}{1-\varepsilon}\Bigr)^me^{-\pi t^2}.
$$

## Depends on

- [Cyclotomic module lattices in the canonical embedding](cyclotomic-module-lattice.md)
- [Smoothing parameter of a lattice](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)

## Proof depends on

- [Exponential moments of a Gaussian on a lattice coset](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/exponential-moments-of-a-gaussian-on-a-lattice-coset.md)
- [Markov's inequality](../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2.4, Lemma 2.11, pp. 10–11 (not read; unverified): background, for a tail bound of this kind.
- The statement in this form and its proof are derived here.
