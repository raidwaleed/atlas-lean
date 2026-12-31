# On $\mathbb{R}^n$, the utilitarian ordering is the only complete and transitive relation that satisfies strong Pareto, anonymity and invariance to individual translations

Let $n \ge 1$, and let $R$ be a complete and transitive relation on $\mathbb{R}^n$, where $u \, R \, v$ means that the utility vector $u$ is socially at least as good as $v$. Write $u \, P \, v$ if $u \, R \, v$ and not $v \, R \, u$. Consider three conditions.

- *Strong Pareto*: if $u_i \ge v_i$ for all $i$ and $u \ne v$, then $u \, P \, v$.
- *Anonymity*: if $v$ is obtained from $u$ by a permutation of the coordinates, then $u \, R \, v$ and $v \, R \, u$.
- *Invariance to individual translations*: for all $u, v, a \in \mathbb{R}^n$, $u \, R \, v$ if and only if $(u + a) \, R \, (v + a)$.

Then $R$ satisfies the three conditions if and only if, for all $u, v \in \mathbb{R}^n$,

$$u \, R \, v \iff \sum_{i=1}^n u_i \ge \sum_{i=1}^n v_i.$$

## Remarks

Continuity of $R$ is not assumed. The first part of [Roberts' interpersonal comparability theorem](roberts-interpersonal-comparability.md) assumes continuity and also invariance under a common positive change of scale; it needs only weak Pareto, and without anonymity it gives a weighted sum. The [d'Aspremont–Gevers characterization of utilitarianism](../../aggregation-theorems/welfare-and-rights-aggregation/daspremont-gevers-utilitarian-characterization.md) concerns social welfare functionals, which rank alternatives for each utility profile, and not one ordering of $\mathbb{R}^n$.

## Expansion

By invariance, $u \, R \, v$ holds exactly when $(u - v) \, R \, 0$. Let $d$ be a vector whose coordinates have sum $0$. If $d \, P \, 0$, then by anonymity each of the $n$ cyclic shifts of $d$ is strictly better than $0$. Adding them one after the other gives, by invariance and transitivity, that their sum is strictly better than $0$; but this sum is $0$. In the same way $0 \, P \, d$ is impossible, so $d$ and $0$ are indifferent. Every vector is the sum of such a $d$ and a vector with all coordinates equal to its mean, and strong Pareto gives the strict comparison of the latter with $0$ when the mean is not $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in d'Aspremont and Gevers's chapter for the characterization of pure utilitarianism, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10 (not read; unverified).
- J. Milnor, "Games against nature", in R. M. Thrall, C. H. Coombs and R. L. Davis (eds.), *Decision Processes*, Wiley, 1954, for the method of the proof (not read; unverified).
