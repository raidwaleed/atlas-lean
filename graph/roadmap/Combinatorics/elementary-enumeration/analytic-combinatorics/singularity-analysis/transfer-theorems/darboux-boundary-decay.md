# Darboux’s coefficient decay theorem

Let $F$ be holomorphic on the open unit disc and continuous on its closure. For an integer $k\ge0$, suppose the periodic function $\theta\mapsto F(e^{i\theta})$ is $C^k$ on $\mathbb R$. Then its ordinary Taylor coefficients at $0$ satisfy

$$
 [z^n]F(z)=o(n^{-k})\qquad(n\longrightarrow\infty).
$$

The differentiability requirement is for the angular boundary trace, not complex differentiability on or across the circle. For $k=0$, the conclusion is simply that the coefficients tend to zero.

## Proof bridge

For $0<r<1$, Cauchy on the radius-$r$ circle gives $r^n[z^n]F=(2\pi)^{-1}\int_0^{2\pi} F(re^{it})e^{-int}\,dt$. For each fixed $n$, uniform continuity on the closed disc allows $r\uparrow1$ inside this integral. Thus the Taylor coefficient equals the $n$th Fourier coefficient of the trace. The $k$th angular derivative is continuous and periodic, and its $n$th Fourier coefficient is $(in)^k$ times that of the trace by periodic integration by parts. Riemann–Lebesgue applies to this derivative, or to the trace itself when $k=0$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.11, Theorem VI.14, Eq. (77), and proof using Eq. (78), p. 436](https://ac.cs.princeton.edu/home/AC.pdf).
