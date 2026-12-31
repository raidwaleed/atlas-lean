# Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination

Replacing a non-constant ground term that is a proper subterm of some left-hand side by a new constant $c$, in all left-hand sides of a finite term rewriting system, and adding the rule that rewrites that term to $c$, does not change whether the system is terminating.

**Lemma (Barguñó, Godoy, Huntingford and Tiwari).** Let $R$ be a finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) over a finite signature $\Sigma$, with terms over $\Sigma$ and a set $X$ of variables, and let $u$ be a *ground* term over $\Sigma$, one in which no variable occurs, that is not a constant and is a proper subterm of the left-hand side of some rule of $R$. Let $c$ be a constant not in $\Sigma$, and for a term $t$ let $t[u := c]$ be the term obtained from $t$ by replacing every occurrence of $u$ by $c$. *Step a)* turns $R$ into the term rewriting system

$$
R' = \{u \to c\} \cup \{\, l[u := c] \to r : (l \to r) \in R \,\}
$$

over $\Sigma \cup \{c\}$. Call a system over a signature *terminating* when its rewrite relation on the terms over that signature and $X$ is [terminating](../abstract-reduction-system.md). Then $R$ is terminating if and only if $R'$ is terminating (the case of Lemma 3.2 of the source without a theory).

## Remarks

The source writes $\mathrm{NF}_{u \to c}(l)$ for $l[u := c]$ (step a), p. 6), where $\mathrm{NF}_R(t)$ is the normal form that $t$ reaches under $R$ if there is only one, and $\mathrm{NF}_{l \to r}(t)$ the same for the single rule $l \to r$ (p. 4). Both are the same term: $c$ does not occur in $u$, so replacing $u$ by $c$ never creates a new occurrence of $u$.

The source's claims beyond the statement above. Lemma 3.2 (p. 6) is more general. It is about rewriting modulo a permutative theory $E$, a set of permutative rules only. There $s \to_{R/E} t$ means $s \to_E^* \to_R \to_E^* t$: one step with $R$, with any number of steps with $E$ before and after it (p. 4). The lemma says that $R/E$ is terminating if and only if $R'/E$ is, and the same for innermost termination. For innermost termination, the statement as given here does not hold without a further assumption, as the example below shows. Whether the source makes such an assumption elsewhere has not been checked. This page has the case of the empty theory $E$, for which $\to_{R/E}$ is $\to_R$. The source uses that case for flat systems, where it combines Lemmas 3.2 and 3.3 with Theorem 8.1 (p. 19).

In the example $E$ is empty, and innermost termination is that of [Innermost rewriting and innermost termination](innermost-rewriting-and-innermost-termination.md): from every term over the signature of the system. Take constants $a, b$, a unary symbol $g$, binary symbols $h, k$, and let $R$ consist of the rules

$$
a \to b, \qquad h(g(a), x) \to k(x, x), \qquad k(x, y) \to h(x, y).
$$

No innermost step uses the second rule, because the $a$ in $h(g(a), x)$ can be reduced. A step with one of the other two rules copies nothing and lowers the number of symbols $a$ and $k$ in the term by one, so $R$ is innermost terminating. Step a) with $u = g(a)$ adds the rule $g(a) \to c$ and turns the second rule into $h(c, x) \to k(x, x)$. No rule of $R'$ applies to $c$, so both steps of $h(c, c) \to k(c, c) \to h(c, c)$ are innermost, and $R'$ is not innermost terminating. The example does not carry over to step b) of [the right-hand version](replacing-ground-subterms-of-right-hand-sides.md), where $c$ can be reduced.

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 4 (normal forms, rewriting modulo a set of equations and permutative theories), Section 3, p. 6 (step a) and Lemma 3.2 with its proof), and Section 8, p. 19 (its use for Theorem 8.2).
