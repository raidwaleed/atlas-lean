# Karp's theorem on back-and-forth systems

Let $L$ be a first-order language, of any cardinality, and let $M$ and $N$ be [$L$-structures](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md) with nonempty domains. A *back-and-forth system* between $M$ and $N$ is a nonempty set $I$ of pairs $(a, b)$, where $a = (a_0, \dots, a_{n-1})$ is a tuple of elements of $M$ and $b = (b_0, \dots, b_{n-1})$ is a tuple of elements of $N$ of the same length $n \ge 0$, such that for every $(a, b) \in I$, with $n$ the length of $a$ and $b$:

1. for every atomic formula $\varphi$ of $L$ whose variables are among $v_0, \dots, v_{n-1}$, $M \models \varphi(a)$ if and only if $N \models \varphi(b)$;
2. for every $c \in M$ there is $d \in N$ such that $(ac, bd) \in I$;
3. for every $d \in N$ there is $c \in M$ such that $(ac, bd) \in I$.

Here $ac$ is the tuple $(a_0, \dots, a_{n-1}, c)$, and $bd$ is the tuple $(b_0, \dots, b_{n-1}, d)$.

There is a back-and-forth system between $M$ and $N$ if and only if $M$ and $N$ are models of the same sentences of the logic [$L_{\infty\omega}$](syntax-and-semantics.md).

## Expansion

Let $I$ be a back-and-forth system. By induction on the formula $\varphi$ of $L_{\infty\omega}$ one proves for all $(a, b) \in I$: if each free variable of $\varphi$ gets as its value an entry of $a$ in $M$, and the entry of $b$ with the same index in $N$, then $\varphi$ is true in $M$ if and only if it is true in $N$. The second and the third condition give the step for the quantifiers. For sentences this is the claim. Conversely, let $M$ and $N$ be models of the same sentences of $L_{\infty\omega}$, and let $I$ be the set of the pairs $(a, b)$ of tuples of the same length that satisfy the same formulas of $L_{\infty\omega}$. The pair of the empty tuples is in $I$. Suppose that $(a, b) \in I$ has length $n$ and that for some $c \in M$ no $d \in N$ satisfies the second condition. Then for each $d \in N$ there is a formula $\varphi_d$, with free variables among $v_0, \dots, v_n$, that is true of $ac$ in $M$ and not true of $bd$ in $N$. The formula $\exists v_n \bigwedge_{d \in N} \varphi_d$ is true of $a$ in $M$ and not true of $b$ in $N$, a contradiction. The third condition follows in the same way. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Karp's article for the characterisation of equivalence for sentences with finite quantifiers by extension of partial isomorphisms, compare the statement with it and give the place.

## Depends on

- [Syntax and semantics of the logics $L_{\omega_1\omega}$ and $L_{\infty\omega}$](syntax-and-semantics.md)
- [Interpreting a first-order language](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

None.

## Sources

- C. R. Karp, *Finite-quantifier equivalence*, in: J. W. Addison, L. Henkin and A. Tarski (eds.), The Theory of Models, North-Holland, 1965, 407–412 (not read; unverified).
- D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge University Press, 2016 (not read; unverified).
