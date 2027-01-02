# Linearization and characteristic determinant at a uniform delayed equilibrium

Consider the refractory-free [Wilson–Cowan connectome](the-delayed-regional-equations-as-a-discrete-delay-solution.md)
with $N\ge 1$ regions, positive time constants $\tau_E,\tau_I$, smooth strictly increasing gains
$S_E,S_I:\mathbb R\to[0,1]$, nonnegative local weights $c_{EE},c_{EI},c_{IE},c_{II}$ and coupling
strength $\kappa\ge 0$. Only the excitatory coupling from region $j$ to region $k$ is delayed, by
$\tau_{kj}>0$. The delays need not be equal. Let the drives be constant and uniform, $P_k=P$ and
$Q_k=Q$, and let $C=(C_{kj})\in\mathbb R^{N\times N}$ be nonnegative with common row sum $c_0$.

For $E^*,I^*\in\mathbb R$, put

$$
h_E=(c_{EE}+\kappa c_0)E^*-c_{EI}I^*+P,\qquad h_I=c_{IE}E^*-c_{II}I^*+Q.
$$

Suppose $E^*=S_E(h_E)$ and $I^*=S_I(h_I)$. Write $s_E=S_E'(h_E)$, $s_I=S_I'(h_I)$ and set

$$
a=\frac{c_{EE}s_E-1}{\tau_E},\quad b=-\frac{c_{EI}s_E}{\tau_E},\quad
c=\frac{c_{IE}s_I}{\tau_I},\quad d=-\frac{1+c_{II}s_I}{\tau_I},\quad g=\frac{\kappa s_E}{\tau_E}.
$$

The constant state $E_k(t)=E^*$, $I_k(t)=I^*$, including its history, is a solution. Its linearization
in excitatory and inhibitory perturbations $x_k,y_k$ is, for $1\le k\le N$,

$$
x_k'(t)=a x_k(t)+b y_k(t)+g\sum_{j=1}^N C_{kj}x_j(t-\tau_{kj}),\qquad
y_k'(t)=c x_k(t)+d y_k(t).
$$

For $\lambda\in\mathbb C$, let $C(\lambda)_{kj}=C_{kj}e^{-\lambda\tau_{kj}}$ and let $I_N$ be the
$N\times N$ identity matrix. The complexified linearization admits a solution
$(x(t),y(t))=e^{\lambda t}(u,v)$ with $(u,v)\ne(0,0)$ in $\mathbb C^N\times\mathbb C^N$ and the same
exponential history if and only if $\chi(\lambda)=0$, where

$$
\chi(\lambda)=\det\begin{pmatrix}
(\lambda-a)I_N-gC(\lambda) & -b I_N \\
-c I_N & (\lambda-d)I_N
\end{pmatrix}.
$$

## Depends on

- [Wilson–Cowan connectome with conduction delays](the-delayed-regional-equations-as-a-discrete-delay-solution.md): the equations, continuous histories and right derivative at zero.
- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): linearization of the rate field on histories with the supremum norm.
- [Complex exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)
- [Leibniz formula for the determinant](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Delayed excitatory drive on a regional history](delayed-excitatory-drive-on-a-regional-history.md): the bounded linear input to the excitatory gain.
- [Fréchet derivative of a composition](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the gain applied to each affine history functional.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Addition law for the complex exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): each delayed term has its own factor $e^{-\lambda\tau_{kj}}$.
- [The complex exponential does not vanish](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/branches-of-complex-powers-and-exponentials/complex-exponential-does-not-vanish.md)
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Sources

The result is derived here from the linked definition of the delayed connectome.
