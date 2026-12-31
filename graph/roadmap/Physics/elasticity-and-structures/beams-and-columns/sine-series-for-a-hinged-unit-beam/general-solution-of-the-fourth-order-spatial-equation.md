# General solution of the fourth-order spatial equation

Let $\omega>0$ be real. Every real-valued function $X$ on the open interval $(0,1)$ that is four times [differentiable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) and satisfies

$$X^{(4)}(x)=\omega^4X(x)\quad\text{for all }x\in(0,1)$$

is of the form

$$X(x)=Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)\quad\text{for all }x\in(0,1)$$

for some real constants $A$, $B$, $C$ and $D$. The identically zero function is included, with $A=B=C=D=0$.

## Depends on

- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Value and second derivative of the fourth-order spatial profile at the origin](fourth-order-spatial-profile-even-initial-data.md): translated to a point $x_0$, the centred profile $P(x)=Ae^{\omega(x-x_0)}+Be^{-\omega(x-x_0)}+C\sin(\omega(x-x_0))+D\cos(\omega(x-x_0))$ has $P(x_0)=A+B+D$ and $P''(x_0)=\omega^2(A+B-D)$.
- First and third derivatives (plain text). The translation $x\mapsto\omega(x-x_0)$ has derivative $\omega$, from the unit derivative of the identity and the constant rules (Mathlib, `hasDerivAt_id`, `HasDerivAt.sub_const`, `HasDerivAt.const_mul`); with the chain rule for $\exp$, $\sin$ and $\cos$ (Mathlib, `Real.hasDerivAt_exp`, `Real.hasDerivAt_sin`, `Real.hasDerivAt_cos`, `HasDerivAt.comp`) and the sum and constant-multiple rules (Mathlib, `HasDerivAt.add`, `HasDerivAt.const_mul`), each derivative of $P$ is again a combination of the four terms, and $P^{(4)}=\omega^4P$ on $\mathbb R$. At $x_0$ the arguments vanish, and $e^0=1$, $\sin0=0$, $\cos0=1$ (Mathlib, `Real.exp_zero`, `Real.sin_zero`, `Real.cos_zero`) give $P'(x_0)=\omega(A-B+C)$ and $P'''(x_0)=\omega^3(A-B-C)$.
- Matching (plain text). Fix $x_0\in(0,1)$ and write $X_k$ for $X^{(k)}(x_0)$. As $\omega>0$, the choice $A+B=\tfrac12(X_0+X_2/\omega^2)$, $D=\tfrac12(X_0-X_2/\omega^2)$, $A-B=\tfrac12(X_1/\omega+X_3/\omega^3)$ and $C=\tfrac12(X_1/\omega-X_3/\omega^3)$ gives $P^{(k)}(x_0)=X_k$ for $k=0,1,2,3$.
- Uniqueness on $(0,1)$ (plain text). Put $Y=X-P$, so $Y^{(4)}=\omega^4Y$ on $(0,1)$ and $Y,Y',Y'',Y'''$ vanish at $x_0$. Let $Z=Y''+\omega^2Y$, so $Z''=\omega^2Z$ and $Z(x_0)=Z'(x_0)=0$, and $W=Z'-\omega Z$, so $W'=-\omega W$ and $W(x_0)=0$. On the open, preconnected interval $(0,1)$ (Mathlib, `isOpen_Ioo`, `isPreconnected_Ioo`) a function differentiable on the interval with zero derivative there is constant (Mathlib, `IsOpen.is_const_of_deriv_eq_zero`); derivatives on the open interval suffice, as each point of an open set has a neighbourhood inside it, so a derivative at every point of $(0,1)$ gives differentiability on $(0,1)$ (Mathlib, `HasDerivAt.differentiableAt`, `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.deriv`). Applied to $e^{\omega x}W$, whose derivative is $e^{\omega x}(\omega W+W')=0$, it gives $e^{\omega x}W=e^{\omega x_0}W(x_0)=0$, so $W=0$ as $e^{\omega x}\ne0$ (Mathlib, `Real.exp_ne_zero`). Applied to $e^{-\omega x}Z$, whose derivative is $e^{-\omega x}W=0$, it gives $Z=0$ in the same way. Applied to $Y'^2+\omega^2Y^2$, whose derivative is $2Y'(Y''+\omega^2Y)=2Y'Z=0$ (Mathlib, `HasDerivAt.mul`), it gives $Y'^2+\omega^2Y^2=0$; both terms are nonnegative and $\omega^2>0$ (Mathlib, `sq_nonneg`, `pow_pos`), so $Y^2=0$, $Y=0$ and $X=P$ on $(0,1)$.
- Back to the stated form (plain text). By $e^{\omega(x-x_0)}=e^{-\omega x_0}e^{\omega x}$ and the subtraction formulas for $\sin$ and $\cos$ (Mathlib, `Real.exp_sub`, `Real.exp_neg`, `Real.sin_sub`, `Real.cos_sub`), with $e^{-\omega(x-x_0)}=e^{\omega x_0}e^{-\omega x}$ from the same two exponential rules, $P$ equals $A'e^{\omega x}+B'e^{-\omega x}+C'\sin(\omega x)+D'\cos(\omega x)$ with $A'=Ae^{-\omega x_0}$, $B'=Be^{\omega x_0}$, $C'=C\cos(\omega x_0)+D\sin(\omega x_0)$ and $D'=D\cos(\omega x_0)-C\sin(\omega x_0)$. The zero function gives zero initial values and so $A'=B'=C'=D'=0$.

## Related results

- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Expansion

- Formalize the statement, derived here.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §5.2, p. 283.
