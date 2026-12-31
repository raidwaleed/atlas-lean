# Discrete trace comparison for cyclic base change

Let $E/F$ be a cyclic extension of number fields of prime degree $\ell$, with generator $\sigma$.
Let $G=\mathrm{GL}_n$, $n\ge 1$. Let $f$ on $G(\mathbb A_F)$ and $\phi$ on $G(\mathbb A_E)$ be
associated Hecke test functions: their ordinary and $\sigma$-twisted orbital integrals match by the
norm, with vanishing on regular classes that are not norms. Let $\mu$ be a unitary character of the
diagonal positive reals in the archimedean ideles of $F$, viewed as scalar matrices, and put
$\mu_E=\mu\circ N_{E/F}$ on the corresponding subgroup for $E$.

For $K=F,E$, set $\mu_F=\mu$, $u_F=1$, $u_E=\sigma$. For $t\ge 0$ and a test function $h$ on
$G(\mathbb A_K)$ write

$$
D_K(h)=\sum_M \frac{|W_0^M|}{|W_0^G|}
\sum_{s\in W(\mathfrak a_M)_{\mathrm{reg}}}
\frac{\operatorname{tr}\bigl(M(s,0)u_K\rho_{Q,t,\mu_K}(0,h)\bigr)}
{|\det(s-1\mid\mathfrak a_M^G)|}.
$$

Here $M$ runs over Levi subgroups containing the fixed minimal Levi, $W_0^M$ and $W_0^G$ are their
respective Weyl groups relative to it, and $Q$ is a parabolic with Levi $M$. The inner sum uses
the Weyl elements acting on the real split space $\mathfrak a_M$ for which $s-1$ is invertible
modulo the split space of $G$, that is, on $\mathfrak a_M^G$. The operator $M(s,0)$ is the global
intertwiner at zero. The action $\rho_{Q,t,\mu_K}(0,h)$ is induced at zero from the discrete
automorphic data on $M$ with the specified central action and norm $t$ of the imaginary part of the
archimedean infinitesimal character. On the $E$ side $u_E$ acts by Galois translation.

**Identity.** For each $t$ and $\mu$ as above,

$$
D_F(f)=\ell\,D_E(\phi).
$$

## Depends on

- [The twisted trace formula and the fundamental lemma for cyclic base change of GLₙ](../twisted-trace-formula-and-fundamental-lemma-for-base-change.md), for the twisted discrete terms and association of test functions
- [Arthur–Selberg invariant trace formula](../../trace-formula-shimura-and-global-langlands/arthur-selberg-invariant-trace-formula.md), for the ordinary discrete terms
- [Eisenstein series and their meromorphic continuation](../../automorphic-forms-on-reductive-groups/eisenstein-series.md), for the induced representations and intertwining operators
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), for the direct product with the positive split center.
- [Topological idele group](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/topological-idele-group.md)
- [Adelic norm](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/adelic-norm.md)
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md), for the cyclic product convention.
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md), for the ordinary orbital integral.
- [Twisted orbital integrals on GLₙ](twisted-orbital-integrals-on-gl-n.md), for the twisted conjugation formula at non-archimedean places.
- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)
- [Levi decompositions of parabolic subgroups](../../../../GroupTheory/linear-groups/parabolic-levi-decomposition.md)
- [Weyl determinant for a block Levi subgroup of GLₙ](../../langlands-l-functions-and-functoriality/block-levi-weyl-determinant.md), for the ordinary block Levi convention.
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [The trace-class ideal and its cyclic trace](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Spectral comparison of Arthur and Clozel](spectral-comparison.md), for the equality of discrete coefficients in Theorem B(ii) used in (17.7)
- [Matching orbital integrals on norm-one slices](matching-orbital-integrals-on-norm-one-slices.md)
- [Slicing a trace with a split central character](slicing-a-trace-with-a-split-central-character.md)
- [The degree factor in the split central integral](the-degree-factor-in-the-split-central-integral.md)

## Expansion

**Norm-one input to check in (17.7).** Put $H_K=G(\mathbb A_K)^1$. At fixed spectral parameter write $D^1_{K,t}(g)$ for the displayed sum on $H_K$: keep the Levi and regular Weyl indices, their weights, the intertwiner and $u_K$, but integrate $g$ in the norm-one action before extending by a split central character. The needed input is

$$
D^1_{F,t}(g)=D^1_{E,t}(h)
$$

for associated norm-one tests. It is a comparison of the full sums, not an equality of individual Levi terms or a restriction to cusp forms. Deriving this input from Theorem B(ii), including the indexing of the spectral data and transfer coefficients, remains a separate step.

**Split center in (17.8).** Write $f_b(x)=f(bx)$ and $\phi_a(y)=\phi(ay)$ for positive diagonal scalars. The cyclic product sends $a$ to $a^\ell$. With compatible quotient measures the slice lemma gives matching at $b=a^\ell$. The norm-one input therefore identifies $P_F(a^\ell)=P_E(a)$ for $P_F(b)=D^1_{F,t}(f_b)$ and $P_E(a)=D^1_{E,t}(\phi_a)$. Under the trace-slicing hypotheses the full sums are the integrals of these functions against the corresponding central characters. With $da,da'$ denoting logarithmic Haar measures the substitution gives $da'=\ell\,da$, hence the stated factor.

Check the source conventions for the norm-one test spaces, the measures in the orbital integrals and the spectral parameter under extension by the character. Verify trace slicing for the actual discrete terms, for example by supplying the integrable bounds in the trace lemma. These are not consequences of the scalar substitution.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §3, p. 20; Chapter 2, §9,
  (9.2)–(9.3), pp. 131–132, §17, (17.7)–(17.8), pp. 197–198; Chapter 3, §4, pp. 202–203,
  especially the two expressions (4.1) and (4.2) on p. 203.
