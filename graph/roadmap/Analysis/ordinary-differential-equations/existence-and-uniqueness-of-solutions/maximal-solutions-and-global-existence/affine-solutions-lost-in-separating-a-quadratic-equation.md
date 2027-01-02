# Affine solutions lost in separating a quadratic equation

In the equation $y'(x)=(x-y(x)+1)^2$, separating variables after the substitution $v=x-y+1$ gives the family

$$
y(x)=x+\frac{2}{1-D e^{2x}}
$$

on intervals where $1-D e^{2x}\ne0$. Separation divides by $1-v^2$, so the constant solutions $v=1$ and $v=-1$ must be checked separately. They give the affine solutions $y=x$ and $y=x+2$, respectively. Setting $D=0$ recovers $y=x+2$; no finite real $D$ in the displayed formula gives $y=x$.

## Remarks

The prime denotes the [ordinary derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) with respect to $x$.

## Proof sketch

Differentiating the substitution gives $v'=1-y'=1-v^2$. Away from $v=\pm1$, integrate $dv/(1-v^2)=dx$. The partial fractions $\tfrac12((1+v)^{-1}+(1-v)^{-1})$, two [reciprocal affine factors](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md) to integrate with their signs fixed on the interval of separation, give

$$
\tfrac12\log\left|\frac{v+1}{v-1}\right|=x+C.
$$

Exponentiation, which inverts the [logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) of the absolute value, with the sign of the quotient restored in the constant, gives $(v+1)/(v-1)=D e^{2x}$. Substitution back gives $(x-y+2)/(x-y)=D e^{2x}$ and hence the displayed family. For either $y=x$ or $y=x+2$ the derivative is one and the right-hand side is one. The fraction $2/(1-D e^{2x})$ can equal $2$ when $D=0$ but cannot equal zero where it is defined.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), §1.5.1, worked substitution, printed p. 46](https://www.jirka.org/diffyqs/diffyqs.pdf#page=46).
