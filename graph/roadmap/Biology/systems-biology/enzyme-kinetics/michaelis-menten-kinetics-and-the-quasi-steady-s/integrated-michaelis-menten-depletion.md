# Integrated form of Michaelis–Menten depletion

Let $k>0$ and $K>0$, and let $c\colon[0,\infty)\to(0,\infty)$ be differentiable with

$$
c'(t)=-\frac{k\,c(t)}{K+c(t)}\qquad(t\ge0),
$$

the [Michaelis–Menten rate](mm-rate.md) with $V_{\max}=k$ and $K_M=K$, at $t=0$ as a derivative within $[0,\infty)$. Write $\Phi(x)=x+K\log x$ for $x>0$. Then:

1. $c$ is strictly decreasing, and $\Phi(c(t))=\Phi(c(0))-k\,t$ for every $t\ge0$;
2. for every $c_\ast$ with $0<c_\ast<c(0)$ and every $t\ge0$, $c(t)>c_\ast$ exactly when $t<(\Phi(c(0))-\Phi(c_\ast))/k$.

## Depends on

- [Michaelis–Menten rate law](mm-rate.md)

## Proof depends on

- [Constancy from a zero right derivative](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md): $t\mapsto\Phi(c(t))+kt$ is continuous on every $[0,T]$, as $c$ is differentiable, hence continuous, and positive (Mathlib, `HasDerivWithinAt.continuousWithinAt`), and has zero right derivative on $[0,T)$, so it is constant on $[0,T]$.
- The chain rule for the logarithm, within $[0,\infty)$ at $t=0$ and two-sided at $t>0$ (Mathlib, `HasDerivWithinAt.log`, `HasDerivAt.log`), so that $(\Phi\circ c)'=c'(1+K/c)=-k$, as $c>0$ and $K+c>0$.
- $\Phi$ is strictly increasing on $(0,\infty)$, as $x\mapsto x$ and $\log$ are (Mathlib, `Real.strictMonoOn_log`). So $c$ is strictly decreasing, as $\Phi(c(t))=\Phi(c(0))-kt$ is, and $c(t)>c_\ast$ exactly when $\Phi(c(t))>\Phi(c_\ast)$.

## Related topics

- [For K > 0 a positive reduced solution passes through every s₀ > 0](exists-reduced-solution.md): existence of such a $c$, through the same function $\Phi$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
