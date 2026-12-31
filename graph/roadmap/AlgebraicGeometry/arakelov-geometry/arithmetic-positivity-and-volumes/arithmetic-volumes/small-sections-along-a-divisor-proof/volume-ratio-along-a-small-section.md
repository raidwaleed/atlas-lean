# Volume ratio along a small section

Let $X$ be a projective complex manifold, and $\bar L$, $\bar A$ smooth hermitian line bundles on
$X$, written additively, with $\bar A$ and $\bar L + \bar A$ positive; put $\Omega = \Omega(\bar L +
\bar A)$, the normalized volume form of $\bar L + \bar A$. For integers $a, b, c \ge 0$, take
$s \in H^0(bA)$ not identically zero on any component, with $\lVert s \rVert_{\sup} \le 1$. Give
$H^0(aL - cA)$ and $H^0(aL + (b - c)A)$ their $L^2$ products for $\Omega$, and set

$$B_{L^2} = \{ t \in H^0(aL - cA) : \langle t, t \rangle \le 1 \}, \qquad B_{\mathrm{sub}} = \{ t \in
H^0(aL - cA) : \langle st, st \rangle \le 1 \}.$$

For real Lebesgue volume, there are $C_1,C_2>0$ depending only on $\bar L$ and $\bar A$ such that

$$\frac12\log \frac{\mathrm{vol}(B_{L^2})}{\mathrm{vol}(B_{\mathrm{sub}})} \ge \dim H^0(a(L+A))
\Bigl(\int_X \log |s| \, \Omega\Bigr) \Bigl(1 + \frac{2C_1}{a} + \frac{3C_2}{a + c}\Bigr)$$

for all $a > 3C_2$ and $c \ge 0$, with the same constants for all integers $b \ge 0$
and all such sections $s$.

## Proof

Since $aL - cA = a(L + A) - (a + c)A$, the
[effective distortion estimate](effective-distortion-estimate-for-a-difference-of-positive-line-bundles.md)
for $\bar L + \bar A$ and $\bar A$, with constants that depend only on these two bundles, bounds
$\operatorname{dist}(a\bar L - c\bar A, \Omega)$ by $\dim
H^0(a(L + A))$ times a factor of the stated form, for $a \ge 1$ and $a + c \ge 3C_2$, in particular
for $a > 3C_2$ and $c \ge 0$. Choose an orthonormal basis $t_i$ of $H^0(aL-cA)$ with $st_i$
orthogonal. Counting each complex axis twice, $\frac12\log(\mathrm{vol}(B_{L^2})/\mathrm{vol}(B_{\mathrm{sub}}))
= \sum_i\log\lVert st_i\rVert = \frac12 \sum_i \log \int |s|^2 |t_i|^2 \, \Omega$, which Jensen's inequality
bounds below by $\frac12 \int \log(|s|^2) \operatorname{dist}(a\bar L - c\bar A, \Omega) \, \Omega$;
as $\log |s| \le 0$, the distortion bound gives the claim.

## Depends on

- [Positivity of hermitian line bundles](../../positivity-of-hermitian-line-bundles.md), for
  positive hermitian line bundles

## Proof depends on

- [Effective distortion estimate for a difference of positive line bundles](effective-distortion-estimate-for-a-difference-of-positive-line-bundles.md)

## Sources

- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009),
  407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: Corollary 1.2.2
  and its setting, p. 11, which Moriwaki presents as a variant of a proposition of Yuan, with its
  proof, p. 12, which takes $C_1$ and $C_2$ from Theorem 1.2.1 for $\bar L + \bar A$ and $\bar A$.
  The arXiv version was read; it was not compared with the published text.
