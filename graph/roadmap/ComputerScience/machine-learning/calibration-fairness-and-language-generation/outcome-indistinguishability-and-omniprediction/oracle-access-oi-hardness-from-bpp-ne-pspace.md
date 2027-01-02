# Oracle-access outcome indistinguishability is hard if BPP differs from PSPACE

Assume $\mathrm{BPP} \ne \mathrm{PSPACE}$. Then there are, for each $d \in \mathbb{N}$, a set $X_d \subseteq \{0,1\}^{d}$, a distribution $D_d$ on $X_d \times \{0,1\}$ and a class $\mathcal{A}_d$ of oracle-access distinguishers for one individual–outcome pair $(x, y) \in X_d \times \{0,1\}$, and there are polynomials $m$ and $e$ with natural-number coefficients, such that the following hold.

- *Sampling.* The family $(D_d)$ can be sampled in time $\exp(\mathrm{poly}(d))$: for some polynomial $s$, one algorithm, running in time polynomial in the length of its input, turns $1^d$ and $2^{s(d)}$ uniformly random bits into a sample from $D_d$.
- *Distinguishers.* The class $\mathcal{A}_d$ is given by a list of $m(d)$ distinguishers, possibly with repetitions, that run in time $\mathrm{poly}(d)$: for every $d$, one and the same randomized oracle algorithm, given $(x, y)$ and a position in the list, runs the distinguisher at that position. It makes $\mathrm{poly}(d)$ oracle queries and reads each answer rounded down to $\mathrm{poly}(d)$ binary digits.
- *Hardness.* Put $\varepsilon_d = 1/(e(d) + 1)$. For every family of predictors $p_d : X_d \to [0,1]$ running in time $\mathrm{poly}(d)$, there are infinitely many $d$ at which $p_d$ is not $\varepsilon_d$-oracle-access outcome indistinguishable for $\mathcal{A}_d$. That is, some $A \in \mathcal{A}_d$ with oracle $p_d$ outputs $1$ on $(x, y)$ and on $(x, \tilde y)$ with probabilities that differ by more than $\varepsilon_d$, where $(x, y)$ is drawn from $D_d$ and, given $x$, $\tilde y$ is $1$ with probability $p_d(x)$ and $0$ otherwise.

The hardness is asymptotic. It says that no such family is $\varepsilon_d$-oracle-access outcome indistinguishable at all sufficiently large $d$, not that indistinguishability fails at every large $d$. The sets, the distributions, the classes and the polynomials do not depend on the predictors; the infinitely many $d$ may depend on them.

Predictors are computed with bounded error, as in the definition of $\mathrm{BPP}$. A family $(p_d)$ runs in time $\mathrm{poly}(d)$ when one randomized algorithm, for every $d$ and every $x \in X_d$, takes time $\mathrm{poly}(d)$ on $x$ and, with probability at least $2/3$ over its random bits, outputs natural numbers $a$ and $b$ with $a/b = p_d(x)$, where $a/0 = 0$. So the predictions are rational and the error probability at each $x$ is at most $1/3$; deterministic algorithms are a special case.

## Depends on

- [Outcome indistinguishability and its access hierarchy](outcome-indistinguishability.md)

## Proof depends on

None.

## Sources

- C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum, G. Yona, "Outcome Indistinguishability", STOC (2021), arXiv:2011.13426, Theorem 6 (Section 1.2); formal statement Corollary 6.11 (Section 6.3).
