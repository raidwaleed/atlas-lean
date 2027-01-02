# Kozen’s proof system for the modal μ-calculus

Fix a set of action labels and a set of propositional letters. The formulas are in positive normal form. They are built from the letters $p$, the negated letters $\neg p$ and the constants $\bot$ and $\top$ by $A\land B$, $A\lor B$, the modalities $[a]A$ and $\langle a\rangle A$ for each action label $a$, and the fixpoint binders $\mu X.F$ and $\nu X.F$. Here the body $F$ is built in the same way with the variable $X$ as a further letter, which occurs in $F$ only positively, that is, never as $\neg X$. Formulas that differ only in the names of bound variables are identified.

The negation $\neg A$ of a formula $A$ is the formula that results from $A$ when $p$ and $\neg p$ are exchanged for every free letter $p$, and $\bot$ with $\top$, $\land$ with $\lor$, $[a]$ with $\langle a\rangle$, and $\mu$ with $\nu$; bound variables stay as they are. The formula $A\to B$ is $\neg A\lor B$.

Write $\vdash_{\mathrm{Koz}} A$ if the formula $A$ has a finite derivation with no premises in the following Hilbert system.

- Its propositional axioms are all substitution instances of classical propositional tautologies, with arbitrary formulas substituted for propositional letters. The tautologies are written with $\bot$, $\top$, $\neg$, $\land$ and $\lor$.
- For each action label $a$, it has the axiom scheme $[a](A\to B)\to([a]A\to[a]B)$ and the necessitation rule from $A$ to $[a]A$.
- It has modus ponens, from $A$ and $A\to B$ to $B$.
- For each body $F$ in which $X$ occurs only positively, it has the axiom $F[(\mu X.F)/X]\to\mu X.F$ and the rule from $F[B/X]\to B$ to $\mu X.F\to B$, for any formula $B$. Here $F[B/X]$ is the capture-avoiding substitution of $B$ for the free occurrences of $X$ in $F$.

A formula in which negation stands before arbitrary subformulas is read as the positive normal form that results when the negations are carried out. This is possible when, after expanding Boolean abbreviations, every occurrence of a bound variable $X$ in the body of its binder is under an even number of negations. This is not part of the formal definition.

See [Formulas of the modal μ-calculus](../mu-formula.md) and [Negation of μ-calculus formulas](../neg.md).

## Remarks

The source's claims beyond the statement above. By the definition of negation, the diamond is the Boolean dual $\langle a\rangle A=\neg[a]\neg A$, and $\nu X.F$ is the Boolean dual $\neg\mu X.(\neg(F[\neg X/X]))$, where $X$ counts as a free letter for the substitution and for the inner negation. For each body $F$ in which $X$ occurs only positively, the dual axiom $\nu X.F\to F[(\nu X.F)/X]$ is derivable, and so is the dual rule: for any formula $B$, if $\vdash_{\mathrm{Koz}} B\to F[B/X]$, then $\vdash_{\mathrm{Koz}} B\to\nu X.F$.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi,” Handbook of Modal Logic, Elsevier (2007), pp. 721–756, doi:10.1016/S1570-2464(07)80015-2; authors’ preprint, Section 6, items (i)–(iii), p. 21.
