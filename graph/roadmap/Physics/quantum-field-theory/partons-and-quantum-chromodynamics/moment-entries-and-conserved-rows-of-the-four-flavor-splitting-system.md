# Moment entries and conserved rows of the four-flavor splitting system

Use the [leading-order incoming splitting functions](leading-order-splitting-functions-for-parton-distributions.md)
with four active quark flavors and the output index first. Take the moment against $x^n$,
not $x^{n-1}$. For the denominator plus prescription the test function includes the entire
polynomial multiplier before its value at $1$ is subtracted.

For $j\ge 0$ put $H_j=\sum_{k=1}^j 1/k$, with $H_0=0$. For integers $n\ge 1$ the moments
$A_n,B_n,C_n,D_n$ of the $qq,qg,gq,gg$ kernels, respectively, are

$$
\begin{aligned}
A_n&=\frac43\left(\frac32-H_n-H_{n+2}\right),\\
B_n&=\frac{1}{n+1}-\frac{2}{n+2}+\frac{2}{n+3},\\
C_n&=\frac43\left(\frac2n-\frac{2}{n+1}+\frac{1}{n+2}\right),\\
D_n&=6\left(-H_{n+1}+\frac1n-\frac{1}{n+1}+\frac{1}{n+2}-\frac{1}{n+3}+\frac{11}{12}-\frac29\right).
\end{aligned}
$$

Write $m_i$ for the moments of $u,d,s,c,\bar u,\bar d,\bar s,\bar c$, let $\Sigma=\sum_{i=1}^8m_i$
be the singlet and let $g$ be the gluon moment. Use the flavor-symmetric convention: the
coefficient $B_n$ for one flavor pair is split equally between the quark and antiquark.
With the common coupling factor removed,
the generator sends $m_i$ to $A_nm_i+B_ng/2$ and $g$ to $C_n\Sigma+D_ng$. On the column
$(\Sigma,g)^{\mathsf T}$ its matrix is

$$
P_n=\begin{pmatrix} A_n&4B_n\\ C_n&D_n \end{pmatrix},\qquad
P_1=\begin{pmatrix}-16/9&4/3\\16/9&-4/3\end{pmatrix} .
$$

The momentum row satisfies $(1,1)P_1=0$. The $qq$ and $qg$ formulas also give $A_0=0$ and
$B_0=2/3$. In a quark minus antiquark difference the gluon inputs cancel, so the valence
row at index zero has zero generator. The $1/x$ terms in $gq$ and $gg$ exclude a full matrix
at $n=0$.

## Depends on

- [Leading-order splitting functions for parton distributions](leading-order-splitting-functions-for-parton-distributions.md)
- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md), for the incoming densities

## Proof depends on

- [Closed form of a finite geometric sum](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Derivatives and integrals of power laws](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Expansion

Separate the evaluation of the denominator plus terms from the assembly of the flavor pairs
and the conservation tests at the two moment indices.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, [*Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets*][feynman1978quantum], Physical Review D 18 (1978), 3320–3343, §III B, Eqs. (3.4)–(3.5), pp. 3324–3325 (not read; unverified), for the species and moment convention.
- M. Miyama and S. Kumano, [*Numerical solution of $Q^2$ evolution equations in a brute-force method*][miyama1996numerical], Computer Physics Communications 94 (1996), 185–215, arXiv version 1 (1995), [Eq. (1.1), p. 3](https://arxiv.org/pdf/hep-ph/9508246v1#page=3) (not read; unverified), [§2.1, Eqs. (2.1)–(2.7), pp. 5–6](https://arxiv.org/pdf/hep-ph/9508246v1#page=5) (not read; unverified), and [Appendices A–B, Eqs. (A.1), (A.3)–(A.4) and (B.1)–(B.2), p. 29](https://arxiv.org/pdf/hep-ph/9508246v1#page=29) (not read; unverified), for the evolution and kernel conventions.
- G. Altarelli and G. Parisi, [*Asymptotic freedom in parton language*][altarelli1977asymptotic], Nuclear Physics B 126 (1977), 298–318 (not read; unverified), for the splitting formalism.

The moment entries and conservation identities are derived here.

[feynman1978quantum]: https://authors.library.caltech.edu/records/a8xmb-q6107
[miyama1996numerical]: https://arxiv.org/abs/hep-ph/9508246v1
[altarelli1977asymptotic]: https://doi.org/10.1016/0550-3213(77)90384-4
