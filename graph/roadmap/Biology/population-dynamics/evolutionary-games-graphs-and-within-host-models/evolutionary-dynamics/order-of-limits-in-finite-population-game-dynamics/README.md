# Order of limits in finite-population game dynamics

The [two-strategy Moran game theorem](../moran-game-weak-selection-large-populati.md) compares the fixation probabilities of a single mutant of type $A$ or $B$, denoted by $\rho_A$ and $\rho_B$, for the payoff matrix $\begin{pmatrix}a&b\\c&d\end{pmatrix}$. Its three parts cover:

1. weak selection first ($wN$): the expansion of $\rho_A$ and its comparisons with $1/N$ and $\rho_B$;
2. population size $N$ tending to infinity at fixed positive payoffs;
3. large population first ($Nw$): the expansion and both comparisons, including all ties $a+b=c+d$.

Here weak selection means replacing each payoff $x$ by $1+wx$ and taking $w\to0^+$. See also [uniqueness of the fixation probability](../../../../population-genetics/moran-model/eq-moran-fixation.md) for the constant relative fitness model.

## How the two orders differ

So, when $a+b\ne c+d$, or $a=c$, or $b=c$, the order of limits changes the fixation asymptotics and the criterion for beating a neutral mutant (the one-third-type rule $a+2b>c+2d$ versus $b>d$ and $a+b\ge c+d$), but not the criterion for one strategy to be favored over the other.

At fixed $N$, expanding the products of fitness ratios to first order in $w$ and then averaging over the possible mutant counts gives the coefficient $(a+2b-c-2d)/6$ in the $wN$ expansion. For fixed positive payoffs, put

$$h(x)=\frac{d+x(c-d)}{b+x(a-b)},\qquad I=\int_0^1\ln h(x)\,dx.$$

The products in the fixation denominator have logarithms approximated by $N\int_0^{j/N}\ln h(x)\,dx$ up to bounded errors, where $j$ is the product length. When $b>d$ and the initial end dominates, the first terms give a geometric sum with ratio $d/b$. Its reciprocal $(b-d)/b$ is the branching-process survival probability for a rare mutant with death-to-birth ratio $d/b$. Under weak selection this expression becomes $w(b-d)/(1+wb)$. The opposite endpoint matters too: the ratio of the two fixation probabilities is approximately $e^{-NI}$ on the exponential scale, meaning $\ln(\rho_A/\rho_B)=-NI+O(1)$. This estimate alone does not decide a tie at $I=0$.

For the transformed payoffs $1+wx$, Taylor expansion of the two logarithms and integration give

$$I(w)=\frac w2(c+d-a-b)-\frac{w^2}{6}(c^2+cd+d^2-a^2-ab-b^2)+O(w^3).$$

When $a+b=c+d$, the quadratic coefficient is $(a-c)(c-b)/6$. If $a=c$ then $b=d$ and the integrand vanishes; if $b=c$ then $a=d$ and it is odd about $1/2$. Otherwise the quadratic term determines the sign for small positive $w$.

## Interpreting a tie

Sample and Allen conclude in Section 6 that the conditions for $\rho_A>\rho_B$ are the same in the $Nw$ and $wN$ limits.

The order can change even the comparison of the two strategies. For $(a,b,c,d)=(2,2,3,1)$ both row sums are $4$. In part 1 the tie requires $b>c$ for $\rho_A>\rho_B$, which fails. In part 3 the product $(c-a)(c-b)$ is positive, so the comparison holds.

The qualification on the tie matters for the other conclusions too. At $(2,3,4,1)$, part 3 gives a first-order coefficient of $2$, not the half-difference $1$. At $(1,3,2,2)$, $b>d$ but $b>c$ rules out $\rho_A>1/N$ in the $Nw$ limit. These are substitutions into the theorem, not additional hypotheses on its payoffs.

## Sources

- Christine Sample, Benjamin Allen, "The limits of weak selection and large population size in evolutionary game theory", *Journal of Mathematical Biology* 75 (2017), 1285–1317, <https://doi.org/10.1007/s00285-017-1119-4>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1610.07081v1.
- Christine Sample, Benjamin Allen, "The limits of weak selection and large population size in evolutionary game theory", arXiv:1610.07081v1 (2016): Definitions 1–4 (orders of limits), Theorems 1–3 ($wN$ limit), Theorem 4 and Corollary 5 (large-$N$ limit and $Nw$ asymptotics), Theorem 6 and Corollary 7 ($\rho_A>1/N$), Theorem 8 and Corollary 9 ($\rho_A>\rho_B$), and Section 6 (Discussion), <https://doi.org/10.48550/arXiv.1610.07081>.
