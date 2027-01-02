# Lacunary cancellation with two orthogonal rank-one probes

Fix a finite $d>0$ and put $s_j=2^j-1$ for $j\ge 1$. Consider a
nonnegative self-adjoint operator $A$ on a complex Hilbert space $H$
and rank-one orthogonal projections $P,Q$ on $H$ with mutually
orthogonal ranges. Write

$$
W(r)=Q\cos(r\sqrt A)P,\qquad
L(s)=sQ(A+s^2I)^{-1}P,\qquad G(s)=Qe^{-A/(4s)}P\quad(s>0).
$$

There are choices of $H,A,P,Q$ with

$$
\inf\{r\ge 0:W(r)\ne 0\}=d,\qquad L(s_j)=0\quad(j\ge 1).
$$

There is a separate choice with the same first arrival $d$ and
$G(s_j)=0$ for every $j\ge 1$. The two cancellations are not required
to hold for the same operator and projections.

Even on all positive integers the corresponding logarithmic rate
need not have a limit. With $\log 0=-\infty$, the sequence
$n^{-1}\log\|L(n)\|$ in the first example has limsup $-d$ and liminf
$-\infty$. In the second example $n^{-1}\log\|G(n)\|$ has limsup
$-d^2$ and liminf $-\infty$. The norms are operator norms.

## Depends on

- [Spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Orthogonal projection onto the line of a unit vector](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Bounded linear operators and the operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Arrival from arithmetic samples of Gaussian and Laplace wave averages](arrival-from-arithmetic-samples-of-gaussian-and-laplace-wave-averages.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Self-adjointness of a real maximal multiplication operator](../../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-a-real-maximal-multiplication-operator.md)

## Expansion

Construct a compactly supported function with the prescribed Laplace
zeros and fix the left endpoint of its support by translation. For the
heat example account for the factor $2r$ in the change of variable
$r\mapsto r^2$. Realize each even wave entry up to a nonzero constant
using two orthogonal unit vectors.

## Sources

The two examples and their integer sampling conclusions are derived here.
