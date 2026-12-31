# Soundness and completeness of the matching procedure for an arbitrary start set

Let $(E,T)$ be an [E-graph](e-graph.md), $p$ a [pattern](pattern-and-e-matching.md) with the set of variables $V(p)$, $t\in T$, and $S$ a finite set of substitutions with values in $T$. Let $\mathrm{match}(p,t,S)$ be the result of the [abstract matching procedure](abstract-matching-procedure.md). It is a finite set of substitutions with values in $T$, and:

1. **Soundness.** Every $\beta'\in\mathrm{match}(p,t,S)$ extends some $\beta\in S$, has the domain $\mathrm{dom}(\beta)\cup V(p)$, and satisfies $E\models\beta'(p)=t$.
2. **Completeness.** Let $\beta\in S$, and let $\gamma$ be a substitution with ground terms as values and the domain $\mathrm{dom}(\beta)\cup V(p)$, such that $E\models\gamma(x)=\beta(x)$ for all $x\in\mathrm{dom}(\beta)$ and $E\models\gamma(p)=t$. Then some $\beta'\in\mathrm{match}(p,t,S)$ extends $\beta$ and satisfies $E\models\beta'(x)=\gamma(x)$ for all $x\in V(p)$.

## Depends on

- [E-graph](e-graph.md)
- [Pattern and E-matching](pattern-and-e-matching.md)
- [Abstract matching procedure](abstract-matching-procedure.md)

## Proof depends on

- [Ground terms that are equal to a represented term of an E-graph](ground-terms-equal-to-a-represented-term.md), for the constant case and the step from a pattern $f(p_1,\dots,p_n)$ to its arguments

## Expansion

- Source check: compare with Section 2.1 of the paper cited below.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 2.1 with Figure 1 (not read; unverified), as background. The statement in this form and its proof are derived here.
