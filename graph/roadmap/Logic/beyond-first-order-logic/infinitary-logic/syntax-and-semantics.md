# Syntax and semantics of the logics $L_{\omega_1\omega}$ and $L_{\infty\omega}$

Let $L$ be a first-order language, that is, a set of function symbols and relation symbols, each with an arity in $\{0, 1, 2, \dots\}$. Let $v_0, v_1, v_2, \dots$ be the variables. [Terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) are formed from variables and function symbols as in first-order logic. The *atomic formulas* are $t_1 = t_2$ and $R(t_1, \dots, t_r)$, for terms $t_i$ and a relation symbol $R$ of arity $r$.

**Syntax.** The formulas of $L_{\infty\omega}$ and their free variables are defined by recursion:

- each atomic formula is a formula, and its free variables are the variables that occur in it;
- if $\varphi$ is a formula, then $\neg \varphi$ is a formula with the same free variables;
- if $\varphi$ is a formula and $k \ge 0$, then $\exists v_k \varphi$ and $\forall v_k \varphi$ are formulas, and their free variables are those of $\varphi$ other than $v_k$;
- if $\Phi$ is a set of formulas, of any cardinality, and the set of the variables that are free in at least one member of $\Phi$ is finite, then the conjunction $\bigwedge \Phi$ and the disjunction $\bigvee \Phi$ are formulas, and their free variables are those that are free in some member of $\Phi$.

The formulas of $L_{\omega_1\omega}$ are defined by the same recursion, with the condition that every set $\Phi$ in the last clause is countable, that is, finite or countably infinite. A *sentence* of $L_{\infty\omega}$ or of $L_{\omega_1\omega}$ is a formula without free variables.

**Semantics.** Let $M$ be an [$L$-structure](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md) with a nonempty domain, also written $M$. An assignment is a sequence $s = (s_0, s_1, \dots)$ of elements of $M$, where $s_k$ is the value of $v_k$. The relation $M \models \varphi[s]$, that $\varphi$ is true in $M$ under $s$, is defined by recursion on $\varphi$:

- $M \models (t_1 = t_2)[s]$ if the terms $t_1$ and $t_2$ have the same [value](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md) under $s$, and $M \models R(t_1, \dots, t_r)[s]$ if the values of $t_1, \dots, t_r$ under $s$ form a tuple in the interpretation of $R$;
- $M \models (\neg \varphi)[s]$ if $M \models \varphi[s]$ does not hold;
- $M \models (\exists v_k \varphi)[s]$ if $M \models \varphi[s']$ for some assignment $s'$ that differs from $s$ at most at the index $k$, and $M \models (\forall v_k \varphi)[s]$ if $M \models \varphi[s']$ for all such $s'$;
- $M \models (\bigwedge \Phi)[s]$ if $M \models \varphi[s]$ for every $\varphi \in \Phi$, and $M \models (\bigvee \Phi)[s]$ if $M \models \varphi[s]$ for at least one $\varphi \in \Phi$.

So $\bigwedge \emptyset$ is always true and $\bigvee \emptyset$ is never true. For a formula $\varphi$ whose free variables are among $v_0, \dots, v_{n-1}$ and a tuple $a = (a_0, \dots, a_{n-1})$ of elements of $M$, $M \models \varphi(a)$ means that $M \models \varphi[s]$ for every assignment $s$ with $s_i = a_i$ for all $i < n$. For a sentence $\varphi$ and $n = 0$ this is written $M \models \varphi$, and $M$ is then called a model of $\varphi$.

## Expansion

- Source-check: look in Marker's book for the definition of the formulas of the two logics and of their truth, compare it with the definition above, in particular the condition on the number of free variables and on the domain, and give the place.

## Depends on

- [Interpreting a first-order language](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

None.

## Sources

- D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge University Press, 2016 (not read; unverified).
