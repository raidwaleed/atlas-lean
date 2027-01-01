# Continuity and strict decrease of the threshold sum

For an integer $r\ge1$ and a real number $x>0$, put

$$
S_r(x)=\sum_{j=1}^{r}x^{-j^2/2}.
$$

The summands are [real powers](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md) of $x$.

The function $S_r$ is continuous on $(0,\infty)$ and strictly decreasing there: for all $0<x<y$ one has $S_r(y)<S_r(x)$.

## Proof sketch

For $x>0$ each summand is $x^{-j^2/2}=(1/\sqrt x)^{j^2}$, by the rules for a [negated exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-neg.md), a [product exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md) and a [natural exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md). So it is continuous on $(0,\infty)$, and so is the finite sum $S_r$.

Let $0<x<y$. Since [real powers with a nonpositive exponent reverse the order](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-nonpos.md), $y^{-j^2/2}\le x^{-j^2/2}$ for every $j$. The first summand, which is $1/\sqrt x$ by the identity above and is present since $r\ge1$, decreases strictly: $(\sqrt x)^2=x<y=(\sqrt y)^2$ by the rule for the [natural power of a real root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-inv-nat-cast-pow.md), so $\sqrt x<\sqrt y$ and $1/\sqrt y<1/\sqrt x$. Adding the summands gives $S_r(y)<S_r(x)$.

## Sources

K. Bielenova, H. Nazarenko and A. Vishnyakova, for the finite sum in the threshold equation (not read; unverified). Its continuity and strict decrease are derived here.
