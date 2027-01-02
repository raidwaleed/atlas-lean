# Strict monotonicity of a gradient on an open convex set with positive-definite Hessian

Let $\Omega\subseteq\mathbb R^n$ be open and convex and let $f:\Omega\to\mathbb R$ be $C^2$. Assume the [Hessian](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md) is positive definite at every point: $D^2f(z)[h,h]>0$ for $z\in\Omega$ and nonzero $h\in\mathbb R^n$. Use the Euclidean dot product to represent $Df(x)$ by the gradient $\nabla f(x)$. If $x,y\in\Omega$ and $x\ne y$, then

$$ (\nabla f(x)-\nabla f(y))\cdot(x-y)>0. $$

## Proof sketch

Integrate the derivative of the gradient on the segment from $y$ to $x$, which lies in $\Omega$ by convexity. Taking the dot product with $h=x-y$ gives the integral of $D^2 f(y+th)[h,h]$ over $0\le t\le1$. This continuous integrand is positive throughout the segment.

The proof uses [Hadamard's lemma](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md) and [Hessian entries as second Fréchet derivatives](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-eq-fderiv-fderiv.md).

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, Chapter 13, §13.8, the Hessian hypothesis and (13.73), p. 417, and the two segment displays and strict inequality in the proof of Lemma 13.41, p. 418 (not read; unverified).
