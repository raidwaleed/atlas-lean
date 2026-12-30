# Least transitive superset without Foundation

[ZF with Foundation omitted](zf-axioms.md) proves that for every set $A$ there is a unique
set $C$ satisfying all three conditions:

1. $A\subseteq C$.
2. $C$ is [transitive](../transitive-sets-and-von-neumann-ordinals/transitive-set.md): every $x\in C$ satisfies $x\subseteq C$.
3. For every transitive set $B$ with $A\subseteq B$, one has $C\subseteq B$.

This $C$ is the *transitive closure* $\mathrm{TC}(A)$. The same theory proves that it is the
union of the range $R_A$ of the [finite union iterates](finite-union-iterates-in-set-theory-without-regularity.md)
$U_n(A)$, where $U_0(A)=A$ and $U_{n+1}(A)=\bigcup U_n(A)$:

$$
\mathrm{TC}(A)=\bigcup R_A=\bigcup_{n\in\omega} U_n(A).
$$

Here $\omega$ is the least inductive set of the theory. The statement includes
$\mathrm{TC}(\varnothing)=\varnothing$.

## Depends on

- [Zermelo–Fraenkel set theory](zf-axioms.md) with Foundation omitted.
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)
- [Finite union iterates in set theory without regularity](finite-union-iterates-in-set-theory-without-regularity.md)

## Proof depends on

- [Union](../zermelo/union-sentence.md)
- [Separation](../zermelo/separation-sentence.md) for induction on $\omega$.
- [Extensionality](../zermelo/extensionality-sentence.md)

## Expansion

Distinguish transitivity of the union from the bound on every iterate by an arbitrary
transitive superset. Both claims are to be derived in the theory without Foundation.

## Sources

The theorem is derived here. The [axiom list](zf-axioms.md) and the
[definition of transitivity](../transitive-sets-and-von-neumann-ordinals/transitive-set.md) supply only the conventions.
