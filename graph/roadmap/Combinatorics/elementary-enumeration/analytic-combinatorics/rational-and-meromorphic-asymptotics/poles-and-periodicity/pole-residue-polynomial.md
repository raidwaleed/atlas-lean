# Residue polynomial for a pole under coefficient extraction

Let $\alpha\in\mathbb C\setminus\{0\}$ and let $m\ge1$ be an integer. Suppose $F(z)=(z-\alpha)^{-m}H(z)$ on a punctured neighbourhood of $\alpha$, where $H$ is holomorphic at $\alpha$ and $H(\alpha)\ne 0$. There is a polynomial $P\in\mathbb C[X]$ such that, for every integer $n\ge0$,

$$\operatorname{Res}_{z=\alpha}\!\left(F(z)z^{-n-1}\right)=\alpha^{-n}P(n).$$

It has degree $m-1$, and its leading coefficient is $(-1)^{m-1}H(\alpha)/(\alpha^m(m-1)!)$.

The left side is the [residue at $\alpha$](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md) of the function $z\mapsto F(z)z^{-n-1}$.

## Remarks

This is the residue itself, before the sign change when it is used as a contribution to $[z^n]F$.

## Proof sketch

Take a small circle about $\alpha$ such that $H$ is holomorphic on its closed disc, $0$ is not in that disc, and the formula for $F$ holds on it away from $\alpha$. The residue integral over it is the Cauchy coefficient of order $m-1$ of $H(z)z^{-n-1}$ at $\alpha$. In the product differentiation rule the term with all $m-1$ derivatives on $z^{-n-1}$ is the only one of top degree in $n$ after removing $\alpha^{-n}$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, Definition 3.5, equation (3.7), and Lemma 3.6 with its proof, pp. 80–81](https://acsvproject.com/PemantleWilsonMelczer23.pdf). In the local quotient notation, $H(\alpha)=m!p(\alpha)/q^{(m)}(\alpha)$.
