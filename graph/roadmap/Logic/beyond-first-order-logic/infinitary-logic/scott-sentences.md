# Scott sentences of countable structures

Let $L$ be a first-order language with countably many symbols, and let $M$ be an [$L$-structure](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md) with a nonempty countable domain. Countable means finite or countably infinite.

There is a sentence $\sigma$ of the logic [$L_{\omega_1\omega}$](syntax-and-semantics.md) such that for every $L$-structure $N$ with a nonempty countable domain

$$N \models \sigma \quad \text{if and only if} \quad N \text{ is isomorphic to } M.$$

Such a sentence is called a *Scott sentence* of $M$.

## Expansion

For a tuple $a$ of elements of $M$ of length $n \ge 0$ one defines formulas $\varphi_a^\alpha$ of $L_{\omega_1\omega}$ with free variables among $v_0, \dots, v_{n-1}$, by recursion on the countable ordinal $\alpha$. The formula $\varphi_a^0$ is the conjunction of all atomic formulas and negations of atomic formulas in these variables that are true of $a$. The formula $\varphi_a^{\alpha + 1}$ is the conjunction of $\varphi_a^\alpha$, of the formulas $\exists v_n \varphi_{ac}^\alpha$ for all $c \in M$, and of the formula $\forall v_n \bigvee_{c \in M} \varphi_{ac}^\alpha$. For a limit ordinal $\alpha$ one takes the conjunction of the $\varphi_a^\beta$ with $\beta < \alpha$. For fixed $a$ and $b$ the truth of $\varphi_a^\alpha$ of $b$ in $M$ can only be lost, and not regained, when $\alpha$ grows. As there are only countably many pairs $(a, b)$, there is a countable ordinal $\alpha$ such that, in $M$, $\varphi_a^\alpha$ implies $\varphi_a^{\alpha + 1}$ for every tuple $a$. Let $\sigma$ be the conjunction of $\varphi_\emptyset^\alpha$, where $\emptyset$ is the empty tuple, and of the sentences that express these implications for all values of the variables. Then $\sigma$ is true in $M$. If $\sigma$ is true in $N$, then the pairs $(a, b)$ such that $\varphi_a^\alpha$ is true of $b$ in $N$ form a back-and-forth system between $M$ and $N$. Since both domains are countable, one can go back and forth through all their elements, and this gives an isomorphism. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Scott's article for the theorem on countable structures and sentences with countable conjunctions, compare the statement with it and give the place.

## Depends on

- [Syntax and semantics of the logics $L_{\omega_1\omega}$ and $L_{\infty\omega}$](syntax-and-semantics.md)
- [Interpreting a first-order language](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

- [Karp's theorem on back-and-forth systems](karp-back-and-forth-theorem.md), for the definition of a back-and-forth system

## Sources

- D. Scott, *Logic with denumerably long formulas and finite strings of quantifiers*, in: J. W. Addison, L. Henkin and A. Tarski (eds.), The Theory of Models, North-Holland, 1965, 329–341 (not read; unverified).
- D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge University Press, 2016 (not read; unverified).
