# Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination

Replacing a non-constant ground term that is a proper subterm of some right-hand side by a new constant $c$, in all right-hand sides of a finite term rewriting system, and adding the rule that rewrites $c$ to that term, does not change whether the system is terminating.

**Lemma (Barguñó, Godoy, Huntingford and Tiwari).** Let $R$ be a finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) over a finite signature $\Sigma$, with terms over $\Sigma$ and a set $X$ of variables, and let $u$ be a *ground* term over $\Sigma$, one in which no variable occurs, that is not a constant and is a proper subterm of the right-hand side of some rule of $R$. Let $c$ be a constant not in $\Sigma$, and for a term $t$ let $t[u := c]$ be the term obtained from $t$ by replacing every occurrence of $u$ by $c$. *Step b)* turns $R$ into the term rewriting system

$$
R' = \{c \to u\} \cup \{\, l \to r[u := c] : (l \to r) \in R \,\}
$$

over $\Sigma \cup \{c\}$. Call a system over a signature *terminating* when its rewrite relation on the terms over that signature and $X$ is [terminating](../abstract-reduction-system.md). Then $R$ is terminating if and only if $R'$ is terminating (the case of Lemma 3.3 of the source without a theory).

## Remarks

The source writes $\mathrm{NF}_{u \to c}(r)$ for $r[u := c]$ (step b), p. 6), where $\mathrm{NF}_R(t)$ is the normal form that $t$ reaches under $R$ if there is only one, and $\mathrm{NF}_{l \to r}(t)$ the same for the single rule $l \to r$ (p. 4). Both are the same term: $c$ does not occur in $u$, so replacing $u$ by $c$ never creates a new occurrence of $u$. For Lemma 3.3 the source gives no separate proof; it says that the proof of Lemma 3.2 carries over to step b) (p. 6).

The source's claims beyond the statement above. Lemma 3.3 (p. 7) is more general. It is about rewriting modulo a permutative theory $E$, a set of permutative rules only. There $s \to_{R/E} t$ means $s \to_E^* \to_R \to_E^* t$: one step with $R$, with any number of steps with $E$ before and after it (p. 4). The lemma says that $R/E$ is terminating if and only if $R'/E$ is, and the same for innermost termination. This page has the case of the empty theory $E$, for which $\to_{R/E}$ is $\to_R$. The source uses that case for flat systems, where it combines Lemmas 3.2 and 3.3 with Theorem 8.1 (p. 19).

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 4 (normal forms, rewriting modulo a set of equations and permutative theories), Section 3, pp. 6–7 (step b), the proof of Lemma 3.2 and Lemma 3.3), and Section 8, p. 19 (their use for Theorem 8.2).
