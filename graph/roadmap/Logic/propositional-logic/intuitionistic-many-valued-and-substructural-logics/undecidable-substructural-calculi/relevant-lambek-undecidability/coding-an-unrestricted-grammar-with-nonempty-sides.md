# Coding an unrestricted grammar by one with nonempty sides

Let $G$ be an [unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) with finite terminal alphabet $\Sigma$ and start symbol $S$, and let $A$ consist of the terminals, $S$ and all nonterminals occurring in the productions of $G$. Either side of a production may be empty. Let $i:A\to N_K$ be a bijection onto a set of fresh symbols and $d\notin N_K$ one more fresh symbol, and write $c(\varepsilon)=d$ and $c(a_1\cdots a_n)=i(a_1)\cdots i(a_n)$ for $n\ge1$.

There is a grammar $K$ over $\Sigma$ with nonterminals $N_K\cup\{d\}$ and start symbol $i(S)$, computed from $G$, such that:

- every production $\ell\to r$ of $K$ has nonempty sides, only nonterminals in $\ell$, and $|\ell|+|r|\ge3$;
- $L(K)=L(G)\setminus\{\varepsilon\}$;
- for all $u,v\in A^*$, including the empty word, $u\Rightarrow_G^*v$ if and only if $c(u)\Rightarrow_K^*c(v)$.

The productions of $K$ are: for each production $\ell\to r$ of $G$ with $\ell r\ne\varepsilon$, the production $c(\ell)\to c(r)$, replaced by $c(\ell)\to c(r)\,d$ when $|c(\ell)|=|c(r)|=1$; for each $X\in N_K\cup\{d\}$ the padding productions $X\to Xd$, $X\to dX$, $Xd\to X$ and $dX\to X$; and for each $a\in\Sigma$ the production $d\,i(a)\to a$.

## Depends on

- [Unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)
- [Language of an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)

## Proof depends on

- [One rewriting step of a grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/rewrites.md): one step rewrites an occurrence $x\ell y\to xry$ of a left side.
- [Rewriting systems with nonempty sides](../../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md): the nonempty-sides condition.
- Preservation: write $\hat\imath$ for the letterwise encoding, with $\hat\imath(\varepsilon)=\varepsilon$, so $\hat\imath(xy)=\hat\imath(x)\hat\imath(y)$ and $c(w)=\hat\imath(w)$ for $w\ne\varepsilon$, while $c(\varepsilon)=d$ does not preserve concatenation. Let $x\ell y\Rightarrow_Gxry$ be a step with $\ell r\ne\varepsilon$. If $\ell\ne\varepsilon$, the source code is $\hat\imath(x)\,c(\ell)\,\hat\imath(y)$; apply the production for $\ell\to r$. When $r\ne\varepsilon$ this gives $\hat\imath(x)\hat\imath(r)\hat\imath(y)$, after removing the trailing $d$ of a lengthened production by $Xd\to X$. When $r=\varepsilon$ the production gives $d$, or $dd$ if $|\ell|=1$: if $xy\ne\varepsilon$, remove these padding symbols into a neighbouring symbol of $\hat\imath(xy)$ by $Xd\to X$ or $dX\to X$; if $xy=\varepsilon$, contract $dd\to d$, leaving $c(\varepsilon)$. If $\ell=\varepsilon$ and $xy=\varepsilon$, the source code is $d$, and the production is $d\to c(r)$, or $d\to c(r)d$ when $|r|=1$, whose trailing $d$ is then removed. If $\ell=\varepsilon$ and $xy\ne\varepsilon$, first create a $d$ between $\hat\imath(x)$ and $\hat\imath(y)$ by $X\to Xd$ or $X\to dX$ on a neighbouring symbol, then proceed as in the previous case. In every case the result is $c(xry)$. A terminal word $w=a_1\cdots a_n$ with $n\ge1$ is reached from $c(w)$ by $i(a_k)\to d\,i(a_k)\to a_k$ (plain text).
- Reflection: the monoid homomorphism $\pi$ with $\pi(i(a))=a$, $\pi(d)=\varepsilon$ and $\pi(a)=a$ for $a\in\Sigma$ maps each production of $K$ to a production of $G$ or to an equality, so it maps each step of $K$ to at most one step of $G$, and $\pi(c(u))=u$; and a terminal word derived in $K$ from $i(S)$ is nonempty, since no production of $K$ shortens a word to length $0$ (plain text).
- The projection is extended from letters to words by concatenation, a monoid homomorphism (Mathlib, `FreeMonoid.lift`), so it commutes with the contexts $x\,\cdot\,y$ of a rewriting step; and the projected steps, each zero or one step of the original grammar, compose to a derivation (Mathlib, `Relation.ReflTransGen.trans`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
