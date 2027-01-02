# Termination of call-by-value evaluation of closed terms in the extended simply typed lambda calculus

Fix a set of base types. The *extended simply typed lambda calculus* has the base types, function types, the unit type with $\langle\rangle$, binary products with pairing $\langle e_1, e_2 \rangle$ and
projections $e \cdot l$, $e \cdot r$, binary sums with injections $l \cdot e$, $r \cdot e$ and case analysis, a type of booleans with the constants $\mathsf{true}$ and $\mathsf{false}$ and conditionals, and
$\mathbf{let}$. Its terms are the well-typed ones. The *values* are the abstractions, $\langle\rangle$, $\mathsf{true}$, $\mathsf{false}$, the pairs whose two components are values and the injections of a value.
One-step reduction $e \mapsto e'$ follows the eager (call-by-value) dynamics from left to right; in particular $\mathbf{let}\ x\ \mathbf{be}\ e_1\ \mathbf{in}\ e_2$ evaluates $e_1$ to a value and substitutes it for $x$, and
nothing is reduced under a binder or in a branch of a conditional or a case analysis.

Every closed term $e$ of type $\tau$ reaches a value in finitely many steps: there is a value $v$ of type $\tau$ such that $e \mapsto^* v$, where $\mapsto^*$ stands for zero or more steps.

See [Types of the extended simply typed lambda calculus](../simply-typed-lambda-calculus-semantics-typing-normalization/extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/ty.md) and
[Intrinsically typed terms of the extended simply typed lambda calculus](../simply-typed-lambda-calculus-semantics-typing-normalization/extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/tm.md) for the syntax,
[Values of the extended simply typed lambda calculus](../simply-typed-lambda-calculus-semantics-typing-normalization/extended-simply-typed-lambda-calculus/call-by-value-dynamics-for-the-extended-simply-t/value.md) and
[Small-step call-by-value reduction in the extended calculus](../simply-typed-lambda-calculus-semantics-typing-normalization/extended-simply-typed-lambda-calculus/call-by-value-dynamics-for-the-extended-simply-t/step.md) for the dynamics and for preservation, and
[Progress for closed terms](../simply-typed-lambda-calculus-semantics-typing-normalization/extended-simply-typed-lambda-calculus/call-by-value-dynamics-for-the-extended-simply-t/progress.md) for progress.

## Remarks

The source's claims beyond the statement above. In Harper's book the booleans can be defined as the sum $\mathrm{unit} + \mathrm{unit}$, with conditionals given by case analysis.

The theorem covers the calculus in which the booleans are the sum $\mathrm{unit} + \mathrm{unit}$: its terms are the terms above in which the type of booleans and its constants and conditional do not occur. For it, termination also follows from strong normalization: every term of the simply typed lambda calculus with products is strongly normalizable, by Tait's reducibility method, and strong normalization also holds with sums. Alternatively, encode $U + V$ in System F as $\Pi X.\, (U \to X) \to (V \to X) \to X$, under which each case reduction is simulated by $\beta$-reductions, and use [strong normalization of System F](../normalization-and-logical-relations/strong-normalization-of-system-f.md). Call-by-value evaluation is one particular reduction sequence, so it terminates.

## Proof sketch

The proof is by Tait's reducibility method. See [Tait reducibility for closed terms of the extended calculus](../simply-typed-lambda-calculus-semantics-typing-normalization/extended-simply-typed-lambda-calculus/termination-of-the-extended-simply-typed-lambda/reducible.md) for the definition, by recursion on the type, of the reducible closed terms.
Every reducible closed term reaches a value. By induction on the term, replacing every free variable of a term, all at once, by a reducible closed term of the same type as the variable gives a reducible closed term. A closed term has no free variables, so it is reducible.

## Sources

- R. Harper, *Practical Foundations for Programming Languages*, Cambridge University Press, 2012 (draft edition of 2012): Chapter 11 (statics and eager dynamics of nullary and binary products, rules 11.2a–11.2h, Theorem 11.1), Chapter 12 (sums, Theorems 12.1–12.2, and booleans as $\mathrm{unit} + \mathrm{unit}$, equation 12.7a), Chapter 4 (the definition form $\mathrm{let}(e_1; x.e_2)$). The second edition, Cambridge University Press, 2016, states the same safety results as Theorems 10.1 and 11.1–11.2.
- J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989: Chapter 6 (strong normalization with products, Section 6.3.3), Section 10.5 (strong normalization also holds with sums) and Section 11.3.4 (sums in System F and simulation of their reductions).
