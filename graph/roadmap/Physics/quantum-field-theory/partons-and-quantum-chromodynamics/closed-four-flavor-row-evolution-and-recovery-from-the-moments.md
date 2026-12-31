# Closed four-flavor row evolution and recovery from the moments

For the eight quark and antiquark types $u,d,s,c,\bar u,\bar d,\bar s,\bar c$ and the gluon,
let $G_i(x,Q^2)$ be the [incoming parton densities](hard-scattering-model.md), $0 < x\le 1$.
At a positive squared scale define the row $M$ by the convergent moments

$$
M_i(n,Q^2)=\int_0^1 x^n G_i(x,Q^2)\,dx .
$$

Fix $Q,Q_0 > \Lambda > 0$, with four active flavors throughout. Assume leading-order evolution
in $\ln Q^2$ with the [one-loop coupling](leading-order-strong-coupling.md) and the
[incoming kernels](leading-order-splitting-functions-for-parton-distributions.md), splitting each
flavor pair's gluon input equally between the quark and antiquark:

$$
\frac{\partial G_i}{\partial\ln Q^2}
=\frac{\alpha_s(Q^2)}{2\pi}\sum_j P^{(0)}_{ij}*G_j,\qquad
(K*G)(x)=\int_x^1 K(z)G(x/z)\,\frac{dz}{z} .
$$

Use the distributional convention for endpoint terms: against a test function $f$, pair $K$
with $z\mapsto\int_0^1 f(zy)G(y)\,dy$. For each integer $n\ge 1$ under consideration assume
absolute integrability of the weighted densities and domination by integrable functions for
differentiation of the moments and exchange of the integrals after the plus subtraction.

Use the [moment entries and singlet block](moment-entries-and-conserved-rows-of-the-four-flavor-splitting-system.md)
$A_n,B_n,C_n,D_n,P_n$. Write $m_i=M_i$ for $1\le i\le 8$, $\Sigma=\sum_i m_i$ and $g=M_9$.
A superscript $0$ denotes the reference scale $Q_0^2$. Set

$$
t=\frac6{25}\ln\frac{\alpha_s(Q_0^2)}{\alpha_s(Q^2)},\qquad
X=P_n^{\mathsf T},\qquad E=\exp(tX),\qquad s=\exp(tA_n).
$$

Then $(\Sigma,g)=(\Sigma^0,g^0)E$ and the individual quark and antiquark outputs are

$$
m_i=\frac{\Sigma}{8}+s\left(m_i^0-\frac{\Sigma^0}{8}\right) .
$$

The seven independent differences among the eight species scale by $s$. In the row convention
$M_j=\sum_i M_i^0 R_{ij}$ the entries, with $i,j\le 8$ and Kronecker delta $\delta_{ij}$, are

$$
R_{ij}=s\delta_{ij}+\frac{E_{11}-s}{8},\quad R_{i9}=E_{12},\quad
R_{9j}=\frac{E_{21}}{8},\quad R_{99}=E_{22} .
$$

For the two eigenvalues $u,v$ of $X$, counted with multiplicity,

$$
E=e^{tv}I+\frac{e^{tu}-e^{tv}}{u-v}(X-vI),
$$

with the quotient interpreted as $te^{tv}$ if $u=v$. At equal scales $R$ is the identity.
Exchanging $Q$ and $Q_0$ gives $R^{-1}$. No crossing of the coupling pole is allowed.
At $n=1$ the row sums of $R$ are one, so total momentum is preserved. At $n=0$ each valence
integral $\int_0^1(G_q-G_{\bar q})\,dx$ is constant when the difference is integrable and
the same operations are justified for its nonsinglet equation. This uses no full zeroth-moment matrix.

**Recovery at a fixed scale.** For one density $G$, all its positive integer moments determine
$G$ almost everywhere if $xG\in L^1(0,1)$. For a real $c$ with $x^cG\in L^1(0,1)$, let
$M(c+i\omega)=\int_0^1 x^{c+i\omega}G(x)\,dx$. If $\omega\mapsto M(c+i\omega)$ is integrable
on $\mathbb R$, then for almost every $0 < x < 1$,

$$
G(x)=\frac{x^{-c-1}}{2\pi}\int_{\mathbb R} x^{-i\omega}M(c+i\omega)\,d\omega .
$$

Neither assertion recovers a density from finitely many moments.

**Model conventions.** The reference densities are inputs, not predictions. The four-flavor
example of Feynman, Field and Fox (1978), §III B, p. 3325 (not read; unverified), uses
$Q_0^2=4\,\mathrm{GeV}^2$ and $xG_g(x,Q_0^2)=(1+9x)(1-x)^4$. The one-loop coupling takes
the correction $C$ in their Eq. (3.1), pp. 3323–3324 (not read; unverified), to be zero.
Their §§III B–C (not read; unverified) use a matrix from their Ref. 18 (not read; unverified)
rather than displaying its entries. Fragmentation moments use
$\int_0^1 z^n D_i^h(z,Q^2)\,dz$ and a separate row matrix $\bar R$. With a specified constant
output-first fragmentation generator $\bar P_n$ in the same time variable, this matrix is
$\exp(t\bar P_n^{\mathsf T})$, not an identification of the two sets of kernels.

## Depends on

- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)
- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Leading-order splitting functions for parton distributions](leading-order-splitting-functions-for-parton-distributions.md)
- [Moment entries and conserved rows of the four-flavor splitting system](moment-entries-and-conserved-rows-of-the-four-flavor-splitting-system.md)
- [Flow of a bounded linear operator](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [The flow of a bounded linear operator solves the linear equation](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/has-deriv-at-linear-flow.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Cayley–Hamilton identity for two-by-two matrices](../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [Uniform polynomial approximation on a closed interval](../../../Analysis/approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Almost-everywhere derivative of an interval integral](../../../Analysis/real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md)

## Expansion

Separate the row action on the nine moments from the two recovery questions: uniqueness from
the full sequence and inversion from an integrable vertical transform.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, [*Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets*][feynman1978quantum], Physical Review D 18 (1978), 3320–3343, §III A, Eq. (3.1), pp. 3323–3324 (not read; unverified), §III B, Eqs. (3.4)–(3.5), pp. 3324–3325 (not read; unverified), for the species, row convention, inverse Mellin transform and reference distributions, and §III C, Eqs. (3.7)–(3.8), p. 3326 (not read; unverified), for fragmentation.
- M. Miyama and S. Kumano, [*Numerical solution of $Q^2$ evolution equations in a brute-force method*][miyama1996numerical], Computer Physics Communications 94 (1996), 185–215, arXiv version 1 (1995), [Eq. (1.1), p. 3](https://arxiv.org/pdf/hep-ph/9508246v1#page=3) (not read; unverified), [§2.1, Eqs. (2.1)–(2.7), pp. 5–6](https://arxiv.org/pdf/hep-ph/9508246v1#page=5) (not read; unverified), and [Appendices A–B, Eqs. (A.1), (A.3)–(A.4) and (B.1)–(B.2), p. 29](https://arxiv.org/pdf/hep-ph/9508246v1#page=29) (not read; unverified), for leading-order evolution.
- G. Altarelli and G. Parisi, [*Asymptotic freedom in parton language*][altarelli1977asymptotic], Nuclear Physics B 126 (1977), 298–318 (not read; unverified), for the splitting formalism.

The row evolution and recovery statements under the given hypotheses are derived here.

[feynman1978quantum]: https://authors.library.caltech.edu/records/a8xmb-q6107
[miyama1996numerical]: https://arxiv.org/abs/hep-ph/9508246v1
[altarelli1977asymptotic]: https://doi.org/10.1016/0550-3213(77)90384-4
