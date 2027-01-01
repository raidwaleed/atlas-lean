# Properties of competitive equilibria with adverse selection

Let $(p^\ast, \alpha^\ast)$ be an equilibrium of an economy $E$ satisfying the assumptions of [perfect competition with adverse selection](perfect-competition-with-adverse-selection.md), with $L$ a constant as in assumption 2 of that page. Then:

1. $(p^\ast, \alpha^\ast)$ is a weak equilibrium of $E$;
2. for every contract $x'$ with $p^\ast(x') > 0$ there is $(\theta, x)$ in the support of $\alpha^\ast$ with $U(x, p^\ast(x), \theta) = U(x', p^\ast(x'), \theta)$ and $c(x', \theta) \ge p^\ast(x')$;
3. $p^\ast$ is continuous;
4. suppose moreover that, for all real numbers $0 \le p \le p'$ with $p' \le c(x_0, \theta_0)$ for some $x_0 \in X$ and $\theta_0 \in \Theta$, all $x, x' \in X$ and all $\theta \in \Theta$, if $U(x, p, \theta) \le U(x', p', \theta)$ then $p' - p \le L\, d(x, x')$. Then $|p^\ast(x) - p^\ast(x')| \le L\, d(x, x')$ for all $x, x' \in X$, and if $X$ is a subset of $\mathbb{R}^k$ and $d$ is the Euclidean distance, then at Lebesgue-almost every point $x$ of $X$ the function $p^\ast$ is differentiable within $X$ at $x$.

## Proof sketch

In item 4 the first bound makes $p^\ast$ Lipschitz on $X$. For $X \subseteq \mathbb{R}^k$ with the Euclidean distance, Rademacher's theorem in the form for a function that is Lipschitz on a set, applied to any extension of $p^\ast$ to $\mathbb{R}^k$, gives that for Lebesgue-almost every $x \in X$ the extension is differentiable within $X$ at $x$; differentiability within $X$ at a point of $X$ depends only on the values on $X$.

## Sources

- E. M. Azevedo and D. Gottlieb, "Perfect competition in markets with adverse selection", authors' accepted version, August 31, 2016 (published version: *Econometrica* 85(1) (2017), 67–105, doi:10.3982/ECTA13434; numbering here is that of the accepted version, and correspondence with the published version is not verified): Section 4.1, Proposition 1, with its proof in the Appendix (Lemmas 3, 4 and 5). In the source, items 1 and 2 are taken from Lemmas 4 and 5, the bound on $|p^\ast(x) - p^\ast(x')|$ from Lemma 3, and the differentiability from this bound by Rademacher's theorem. The source states the bound and the differentiability under its assumption of bounded marginal rates of substitution for prices in the image of $c$; item 4 here makes an additional assumption.
