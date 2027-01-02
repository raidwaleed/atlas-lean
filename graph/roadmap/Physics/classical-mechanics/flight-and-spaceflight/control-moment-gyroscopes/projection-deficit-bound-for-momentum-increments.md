# Projection deficit bound for finite CMG momentum increments

Let $H$ be the momentum of $m\ge 4$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. Fix real angles $\delta$ modulo $2\pi$. Let $C=DH(\delta)$ have rank $r$ and let the columns of $N\in\mathbb R^{m\times(m-r)}$ be any basis of $\ker C$.

For a unit vector $u\in\mathbb R^3$ write $D(u)$ for the projection deficit at $\delta$ and $a_i=u^\top\hat h_i(\delta_i)$ for the projection of the unit spin axis of rotor $i$. Let $Q$ be the Hessian of $\alpha\mapsto u^\top H(\delta+N\alpha)$ at zero.

For every $\alpha\in\mathbb R^{m-r}$, with $v=N\alpha$,

$$
\begin{aligned}
&\left|u^\top\bigl(H(\delta+v)-H(\delta)\bigr)-\tfrac12\alpha^\top Q\alpha\right|\\
&\quad\le \frac{\sqrt{D(u)}}{6}\|v\|_2^3
+\frac{h_0}{24}\sum_{i=1}^m |a_i|v_i^4.
\end{aligned}
$$

If $D(u)=0$, the same absolute error is at most $h_0\|v\|_2^4/24$. This fourth-order bound applies to the straight increment $v$. It makes no assertion about the error along an arbitrary curve with initial velocity $v$.

## Depends on

- [Projected CMG momentum in null-space coordinates](projected-momentum-in-null-space-coordinates.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)

## Proof depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Exact remainder for a CMG null-space increment](exact-remainder-for-a-null-space-increment.md)
- [Projection deficit and the torque Jacobian](projection-deficit-and-torque-jacobian.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Check the cubic and quartic remainder bounds for positive, negative and zero angle increments. Verify the coefficient involving $D(u)$, the bound on the weighted fourth powers and the specialization at zero deficit.

## Sources

The momentum and angle conventions are those of the linked ATLAS page on single-gimbal dynamics. The error estimate for arbitrary projection directions and its zero-deficit specialization are derived here.
