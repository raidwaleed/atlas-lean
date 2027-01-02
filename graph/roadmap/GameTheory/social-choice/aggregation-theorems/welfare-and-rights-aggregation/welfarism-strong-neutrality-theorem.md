# Welfarism theorem (strong neutrality)

Let $n\ge 0$, and let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$. A *utility profile* is a function $u\colon X\to\mathbb{R}^n$, and $\mathcal{U}$ denotes the set of all utility profiles. An *ordering* is a complete and transitive relation. Let $F$ be a map that assigns to every $u\in\mathcal{U}$ an ordering $R_u=F(u)$ of $X$, and suppose that:

- (*independence of irrelevant alternatives*) for all $u,u'\in\mathcal{U}$ and all $x,y\in X$ with $u(x)=u'(x)$ and $u(y)=u'(y)$, $x\,R_u\,y$ iff $x\,R_{u'}\,y$;
- (*Pareto indifference*) for every $u\in\mathcal{U}$ and all $x,y\in X$ with $u(x)=u(y)$, both $x\,R_u\,y$ and $y\,R_u\,x$.

Then there is an ordering $R^{\ast}$ of $\mathbb{R}^n$ such that, for every $u\in\mathcal{U}$ and all $x,y\in X$,

$$x\,R_u\,y\iff u(x)\,R^{\ast}\,u(y).$$

See [Social welfare functional](social-welfare-functional.md) for such maps $F$ on a domain of utility profiles that may be smaller, and for further conditions on them.

## Proof sketch

1. *Neutrality across distinct pairs.* For all distinct $x,y\in X$, all distinct $x',y'\in X$ and all profiles $u,u'\in\mathcal{U}$ with $u(x)=u'(x')$ and $u(y)=u'(y')$, we have $x\,R_u\,y\iff x'\,R_{u'}\,y'$. First let $y'=y$ and $x'\notin\{x,y\}$. Choose a profile $u''$ with $u''(x)=u''(x')=u(x)$ and $u''(y)=u(y)$. By Pareto indifference $x$ and $x'$ are socially indifferent at $u''$, so $x\,R_{u''}\,y\iff x'\,R_{u''}\,y$, and independence of irrelevant alternatives carries the two sides to $u$ and to $u'$. The case $x'=x$ and $y'\notin\{x,y\}$ is the same. Since $\lvert X\rvert\ge 3$, finitely many such replacements of one member of a pair lead from $(x,y)$ to $(x',y')$. If $(x',y')=(x,y)$, the claim is independence of irrelevant alternatives.
2. *Equal utility vectors.* By Pareto indifference, whenever $u(x)=u(y)$ we have $x\,R_u\,y$ and $y\,R_u\,x$.
3. Define $v\,R^{\ast}\,w$ iff $x\,R_u\,y$ for some $u\in\mathcal{U}$ and distinct $x,y\in X$ with $u(x)=v$ and $u(y)=w$. By step 1 this is the same as for every such $u$, $x$ and $y$. The relation is complete, since some profile takes the values $v$ and $w$ at two distinct alternatives. It is transitive: for $v,w,t\in\mathbb{R}^n$ choose a profile that takes these values at three distinct alternatives, and use the transitivity of $R_u$. For distinct $x,y$ the equivalence of the theorem is the definition of $R^{\ast}$; for $x=y$ both sides hold.

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 3.3: Theorem 3.5 (formal welfarism from Strong neutrality under domain universality) and Theorem 3.7 (on the universal domain, Pareto indifference and Binary independence imply Strong neutrality; its proof uses $\lvert X\rvert\ge 3$).
- Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective Choice*, *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061), Lemmas 2 and 3 (not read; unverified).
