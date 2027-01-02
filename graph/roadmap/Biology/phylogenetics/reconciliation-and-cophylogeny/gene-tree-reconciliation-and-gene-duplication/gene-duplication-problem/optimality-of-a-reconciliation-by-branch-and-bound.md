# Optimality of a reconciliation by branch and bound

Let $S$, $G$, the reconciliations and the counts $\mathrm{dup}_R$ be as in [Poisson maximum likelihood reconciliation](poisson-maximum-likelihood-reconciliation.md), and let $p(s,d)\ge0$ be any nonnegative weights for $s\in V(S)$ and $d=0,1,2,\ldots$, for instance the Poisson weights there. The likelihood of a reconciliation is $L(R)=\prod_{s}p(s,\mathrm{dup}_R(s))$. For sets $A=(A_s)_{s\in V(S)}$ of allowed counts, $A_s\subseteq\{0,1,2,\ldots\}$, let $M^A$ be the table of that page for the weights that agree with $p(s,d)$ for $d\in A_s$ and are $0$ for $d\notin A_s$, and let

$$
B(A)=M^A\big(\mathrm{root}(S),|L(G)|-1\big),
$$

where $|L(G)|$ is the number of leaves of $G$.

Fix a number $b\ge0$ and a list $s_1,\ldots,s_N$ of all vertices of $S$, each once. A family $A$ is *pruned* at step $i$, for $1\le i\le N+1$, if $B(A)\le b$ or

- $i\le N$ and, for every integer $d$ with $0\le d\le|V(G)|$, the family obtained from $A$ by replacing $A_{s_i}$ by $A_{s_i}\cap\{d\}$ is pruned at step $i+1$;
- $i=N+1$ and no reconciliation $R$ has $\mathrm{dup}_R(s)\in A_s$ for all $s$.

**Theorem.** For some list $s_1,\ldots,s_N$ as above, which depends on $S$ alone, the following holds for all weights $p$ and every reconciliation $R$: the value $L(R)$ is the greatest value of $L$ over all reconciliations if and only if, with $b=L(R)$, the family in which every $A_s$ is the set of all nonnegative integers is pruned at step $1$.

## Remarks

The theorem does not assume that some reconciliation follows maximizing choices in the table, as the theorem on [Poisson maximum likelihood reconciliation](poisson-maximum-likelihood-reconciliation.md) does. Instances in which no reconciliation follows such choices are called *hard*; they are handled by branch and bound, with constrained re-runs of the recursion for the table, which here are the values $B(A)$. This is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

For every reconciliation $R'$ whose counts are allowed by $A$, the likelihood $L(R')$ is at most $B(A)$, since the table is an upper bound for every choice of weights. So a family with $B(A)\le b$ contains no reconciliation with likelihood above $b$. If all vertices of the list have been treated and some reconciliation $R'$ has allowed counts, these counts are the only allowed ones and $B(A)=L(R')$. By induction from step $N+1$ down to step $1$, a family that occurs at a step is pruned there exactly when every reconciliation with allowed counts has likelihood at most $b$.

## Sources

- P. Górecki, G. J. Burleigh, O. Eulenstein, "Maximum likelihood models and algorithms for gene tree evolution with duplications and losses", BMC Bioinformatics 12 (Suppl 1): S15 (2011), <https://doi.org/10.1186/1471-2105-12-s1-s15>, PMCID PMC3044269, for the treatment of hard instances by branch and bound (not read; unverified).
