# Norm of a single wave mode in graph coordinates

For $t\in\mathbb R$ and $\lambda\ge0$ put $c=\cos(t\sqrt\lambda)$, $q=\sin(t\sqrt\lambda)/\sqrt\lambda$ with $q=t$ at zero, and $w=\sqrt{1+\lambda}$. Set

$$F_t(\lambda)=\begin{pmatrix}c&wq\\-\lambda q/w&c\end{pmatrix},\qquad h=|q|/w.$$

In the Euclidean operator norm on $\mathbb C^2$,

$$\|F_t(\lambda)\|=\frac{\sqrt{4+h^2}+h}{2}.$$

Here $h\le |t|$ and, if $\lambda>0$, also $h\le1/\sqrt{\lambda(1+\lambda)}$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Singular values of a linear map](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Complex sine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Complex cosine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Sum of squares of complex sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md)
- [Absolute bound for the real sine](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/sine-absolute-bound.md)
- [Complex derivative of sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): on the real axis $|\sin x|\le |x|$.
- [The spectrum of a real 2 × 2 matrix is its set of characteristic roots](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md): apply to the real matrix $F_t(\lambda)^*F_t(\lambda)$.
- [The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Expansion

Check that the characteristic polynomial of the squared singular values is $z^2-(2+h^2)z+1$. The double root case includes every mode with $q=0$.

## Sources

Derived here from the linked results.
