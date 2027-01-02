# Reverse-gelation time under Michaelis–Menten cleavage of crosslinks

Let $k_{cat}>0$, $K_m>0$ and $E>0$ (a constant enzyme concentration), and let $c\colon[0,\infty)\to(0,\infty)$ be differentiable with

$$
c'(t)=-\frac{k_{cat}\,E\,c(t)}{K_m+c(t)},\qquad c(0)=c_0>0,
$$

the [Michaelis–Menten rate](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md) for the concentration of intact crosslinks. Let $f\ge3$ and $\alpha_0\in(0,1]$, and in the [Flory–Stockmayer branching tree model](../network-formation-and-swelling/flory-stockmayer-branching-tree-model.md) with functionality $f$ use at time $t$ the branching probability $\alpha(t)=\alpha_0\,c(t)/c_0$. Let $\alpha_c=1/(f-1)$ be the [gel point](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md).

1. $c$ is strictly decreasing, and $c(t)+K_m\log c(t)=c_0+K_m\log c_0-k_{cat}E\,t$ for all $t\ge0$.
2. If $\alpha_0\le\alpha_c$, then at every time $t\ge0$ the molecule containing a chosen branch unit is finite almost surely.
3. If $\alpha_0>\alpha_c$, let

$$
t_c=\frac{1}{k_{cat}E}\Bigl(K_m\log\frac{\alpha_0}{\alpha_c}+c_0\Bigl(1-\frac{\alpha_c}{\alpha_0}\Bigr)\Bigr).
$$

Then the molecule containing a chosen branch unit is infinite with positive probability at the times $t<t_c$, and finite almost surely at the times $t\ge t_c$.

If $c_0$ is small compared with $K_m$, the time $t_c$ is close to $\frac{K_m}{k_{cat}E}\log\frac{\alpha_0}{\alpha_c}$, which depends on the enzyme constants only through $k_{cat}/K_m$.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Flory–Stockmayer branching tree model of gelation](../network-formation-and-swelling/flory-stockmayer-branching-tree-model.md)
- [Gel point of a branching polymerization](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md)

## Proof depends on

- [Integrated form of Michaelis–Menten depletion](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/integrated-michaelis-menten-depletion.md): with $k=k_{cat}E$ and $K=K_m$, $c$ is strictly decreasing, $\Phi(c(t))=\Phi(c_0)-k_{cat}E\,t$, and $c(t)>c_\ast$ exactly when $t<(\Phi(c_0)-\Phi(c_\ast))/(k_{cat}E)$, for $0<c_\ast<c_0$.
- [Gel point of a branching polymerization](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md): for $\alpha\in[0,1]$, the molecule of the root is infinite with positive probability exactly when $\alpha>\alpha_c$, and otherwise finite almost surely.
- $\alpha(t)=\alpha_0c(t)/c_0\in(0,\alpha_0]\subseteq[0,1]$, as $0<c(t)\le c_0$; and $\Phi(c_0)-\Phi(c_0\alpha_c/\alpha_0)=c_0(1-\alpha_c/\alpha_0)+K_m\log(\alpha_0/\alpha_c)$ (Mathlib, `Real.log_div`), which gives $t_c$ (plain text).
- For the closing remark, with $r=\alpha_0/\alpha_c>1$: $t_c-\frac{K_m}{k_{cat}E}\log r=\frac{c_0(1-1/r)}{k_{cat}E}$, and $1-1/r\le\log r$ (Mathlib, `Real.one_sub_inv_le_log_of_pos`), so this difference is at most $c_0/K_m$ times the main term $\frac{K_m}{k_{cat}E}\log r$, uniformly in $r$.

## Related topics

- [For K > 0 a positive reduced solution passes through every s₀ > 0](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/exists-reduced-solution.md), for the existence of $c$

## Expansion

- Formalize the statement, derived here. The model assumptions (enzyme not depleted, uniform cleavage, no transport limitation, the fraction of intact crosslinks as the branching probability) are those fixed by the statement: a constant $E$ and $\alpha(t)=\alpha_0c(t)/c_0$ in the linked branching tree model.

## Sources

- The statement and its proof are derived here.
