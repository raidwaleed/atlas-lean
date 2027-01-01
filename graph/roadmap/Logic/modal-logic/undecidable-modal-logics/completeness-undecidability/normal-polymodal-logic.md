# Normal polymodal logic

Let $I$ be a set, the *signature*, whose elements label unary modalities. The *modal formulas* in this signature are generated from the propositional variables $p_0,p_1,\ldots$ by negation, disjunction and the boxes $\Box_i$ for $i\in I$. The implication $\varphi\to\psi$ is the formula $\neg\varphi\lor\psi$. A *classical propositional tautology* is a modal formula that is true under every assignment of truth values to the propositional variables and to the formulas of the form $\Box_i\psi$, with negation and disjunction evaluated by their truth tables.

A *normal modal logic* in this signature is a set $L$ of modal formulas such that

1. $L$ contains every classical propositional tautology;
2. $L$ contains, for each $i\in I$, the axiom $\Box_i(p_0\to p_1)\to(\Box_i p_0\to\Box_i p_1)$;
3. $L$ is closed under modus ponens: if $\varphi\in L$ and $\varphi\to\psi\in L$, then $\psi\in L$;
4. $L$ is closed under uniform substitution: if $\varphi\in L$, then $L$ contains every formula that results from $\varphi$ when each propositional variable $p_n$ is replaced by a formula $\sigma(n)$, for all $n$ at once;
5. $L$ is closed under necessitation for each $i\in I$: if $\varphi\in L$, then $\Box_i\varphi\in L$.

If $I=\varnothing$, there are no boxes, and items 2 and 5 ask nothing.

**Notation.** The other Boolean connectives have their usual definitions, and $\Diamond_i\varphi$ abbreviates $\neg\Box_i\neg\varphi$. Write $\mathbf K_I$ for the least normal modal logic in the signature $I$, and $\mathbf K_I\oplus\Sigma$ for the least such logic containing a set $\Sigma$ of extra axioms. It consists of the formulas that are obtained from the members of $\Sigma$, the classical propositional tautologies and the axioms in item 2 by the rules in items 3 to 5. A logic is *finitely axiomatizable* if it has the form $\mathbf K_I\oplus\Sigma$ with $\Sigma$ finite. The *inconsistent logic* is the set of all formulas of the signature; it is a normal modal logic. This paragraph is not part of the formal statement.

## Remarks

The source's claims beyond the statement above. The definition uses Thomason’s primitives. Holliday and Litak list implication, conjunction, disjunction, falsity, the box and the diamond in their notation.

The [unimodal Hilbert calculus](../../normal-modal-logics/derivable.md) instead takes the extra axioms as written and has no substitution rule; the closure under uniform substitution here applies to the extra axioms as well.

On a page that links this one and leaves open which sets a modal signature may be, the signature is finite.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, 341–345 (1982), <https://doi.org/10.4064/-9-1-341-345>, p. 341 (signature, axioms, and rules), and p. 344 (use of the inconsistent logic).
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §2, pp. 6–7 (propositional variables, normality in each modality and closing a set of axioms).
