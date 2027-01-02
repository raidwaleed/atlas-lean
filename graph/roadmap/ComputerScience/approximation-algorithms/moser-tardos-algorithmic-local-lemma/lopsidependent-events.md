# Lopsidependent events in the variable model

Take a finite set $V$ of variables, each variable $v \in V$ with values in a measurable space $X_v$, and finitely many events $A_i$. Each event $A_i$ has a set $\mathrm{vbl}(A_i) \subseteq V$ of designated variables and is given by a measurable set of assignments of values to these variables. For an assignment $f$ of values to all the variables, write $f \in A_i$ when the restriction of $f$ to $\mathrm{vbl}(A_i)$ belongs to that set. The set $\mathrm{vbl}(A_i)$ can be empty, and it need not be a minimal set of variables that determines $A_i$.

Two events $A_i$ and $A_j$ are called *lopsidependent* when there are assignments $f$ and $g$ of values to all the variables such that

- $f(v) = g(v)$ for every variable $v$ outside $\mathrm{vbl}(A_i) \cap \mathrm{vbl}(A_j)$;
- $f \in A_i$ and $g \in A_j$;
- $f \notin A_j$ or $g \notin A_i$.

## Remarks

See [Events with disjoint variable sets are never lopsidependent](not-lopsidependent-of-disjoint.md) for the case in which no designated variable is shared.

See [Lopsided Moser-Tardos theorem](lopsided-moser-tardos.md) for the use of this relation in the analysis of the resampling algorithm.

The relation is symmetric, and no event is lopsidependent with itself. If $A_i$ and $A_j$ are lopsidependent, then $i \ne j$ and the two events share a designated variable. The converse fails: two events $A_i$ and $A_j$ with $i \ne j$ that have the same designated variables, at least one, and the same set of assignments share a designated variable and are not lopsidependent. This is not part of the definition.

## Sources

- Robin A. Moser and Gábor Tardos, "A Constructive Proof of the General Lovász Local Lemma", Journal of the ACM 57(2), 2010.
