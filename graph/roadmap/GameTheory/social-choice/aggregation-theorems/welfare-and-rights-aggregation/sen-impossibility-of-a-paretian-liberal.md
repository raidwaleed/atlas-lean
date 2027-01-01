# Sen's impossibility of a Paretian liberal

Let $N=\{1,\dots,n\}$ with $n\ge 0$, and let $X$ be a set of alternatives. An *ordering* of $X$ is a complete and transitive relation on $X$, and the *strict part* $P$ of a relation $R$ on $X$ is given by $x\,P\,y$ iff $x\,R\,y$ and not $y\,R\,x$. A *profile* is a tuple $R=(R_1,\dots,R_n)$ of orderings of $X$, with strict parts $P_1,\dots,P_n$.

There is no map $f$ that assigns to every profile $R$ a relation $R^f$ on $X$, with strict part $P^f$, and has all three of the following properties:

1. for every profile $R$, the relation $R^f$ is reflexive and complete, and $P^f$ has no cycle: there are no $k\ge 1$ and $x_1,\dots,x_k\in X$ with $x_1\,P^f\,x_2\,P^f\cdots P^f\,x_k\,P^f\,x_1$;
2. (*weak Pareto principle*) for every profile $R$ and all $x,y\in X$, if $x\,P_i\,y$ for every $i\in N$, then $x\,P^f\,y$;
3. (*minimal liberalism*) there are individuals $j\ne k$, alternatives $x\ne y$ and alternatives $z\ne w$ such that, for every profile $R$, $x\,P_j\,y$ implies $x\,P^f\,y$, $y\,P_j\,x$ implies $y\,P^f\,x$, $z\,P_k\,w$ implies $z\,P^f\,w$, and $w\,P_k\,z$ implies $w\,P^f\,z$.

In property 3 the individual $j$ is *decisive over* the pair $\{x,y\}$, and $k$ over the pair $\{z,w\}$. The two pairs may share alternatives.

See [Social decision function and minimal liberalism](social-decision-function-and-minimal-liberalism.md) for the notion of a social decision function.

## Remarks

The source's claims beyond the statement above. This is Theorem II of Sen (1970, Section II, p. 154). It strengthens Theorem I there (p. 153), whose liberalism condition (Condition L) gives every individual a pair of alternatives over which that individual is decisive; with at least two individuals, Condition L implies minimal liberalism. When the two pairs in minimal liberalism are different, Sen's proof exhibits a set of three or four alternatives with no best element (p. 154).

Sen's theorem is about social decision functions, for which $R^f$ generates a choice function: every nonempty subset $S$ of $X$ contains a best element, an $x\in S$ with $x\,R^f\,y$ for every $y\in S$. The statement above covers them: if $P^f$ had a cycle, its alternatives would form a nonempty set without a best element.

## Proof sketch

Suppose that $f$ has the three properties, with individual $j$ decisive over $\{x,y\}$ and individual $k\ne j$ decisive over $\{z,w\}$. In each case below, choose a profile in which the stated individuals rank the named alternatives as indicated (with all remaining alternatives ranked below them in any order), and in which every other individual $i\notin\{j,k\}$ ranks the named alternatives in any order compatible with the unanimity used; such profiles exist, and $f$ is defined at every profile.

1. The two pairs coincide, say both are $\{x,y\}$. Let $x\,P_j\,y$ and $y\,P_k\,x$. Decisiveness gives $x\,P^f\,y$ and $y\,P^f\,x$, contradicting the asymmetry of the strict part $P^f$.
2. The pairs share exactly one alternative; after relabeling, $j$ is decisive over $\{x,y\}$ and $k$ over $\{y,z\}$ with $x,y,z$ distinct. Let $j$ rank $z\,P_j\,x\,P_j\,y$, let $k$ rank $y\,P_k\,z\,P_k\,x$, and let every other individual rank $z$ above $x$. Decisiveness gives $x\,P^f\,y$ and $y\,P^f\,z$, and since everyone prefers $z$ to $x$, the weak Pareto principle gives $z\,P^f\,x$. This is a strict social cycle on $\{x,y,z\}$.
3. The pairs are disjoint, with $x,y,z,w$ distinct. Let $j$ rank $w\,P_j\,x\,P_j\,y\,P_j\,z$, let $k$ rank $y\,P_k\,z\,P_k\,w\,P_k\,x$, and let every other individual rank $w$ above $x$ and $y$ above $z$. Decisiveness gives $x\,P^f\,y$ and $z\,P^f\,w$, while the weak Pareto principle gives $w\,P^f\,x$ and $y\,P^f\,z$. Hence $x\,P^f\,y\,P^f\,z\,P^f\,w\,P^f\,x$, a strict social cycle.

In cases 2 and 3 the cycle contradicts property 1. Its alternatives form a finite nonempty set in which every element is strictly beaten by another one, so this set has no best element for $R^f$.

## Sources

- [Amartya Sen, *The Impossibility of a Paretian Liberal*, *Journal of Political Economy* 78(1):152–157, 1970](https://doi.org/10.1086/259614), Section II: Definition 3 (pp. 152–153), Theorem II and its proof (p. 154).
