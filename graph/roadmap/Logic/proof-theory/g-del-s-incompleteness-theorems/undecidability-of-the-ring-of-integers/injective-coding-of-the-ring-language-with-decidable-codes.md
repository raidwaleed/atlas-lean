# Injective coding of the language of rings with decidable sets of codes

Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality. Its [terms](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) are built over the variables $v_0, v_1, v_2, \dots$. Its formulas are built from $\bot$ and equations between terms with $\to$ and $\forall$ over the same variables, and $\neg \varphi$ denotes the formula $\varphi \to \bot$. Formulas that differ only in the names of bound variables are identified. A sentence is a formula without free variables. Define the closed $\mathcal{L}_{\mathrm{ring}}$-terms $t_n$ ($n \in \mathbb{N}$) recursively by $t_0 := 0$ and $t_{n+1} := t_n + 1$.

**Lemma.** There exists an injective coding $e \mapsto \ulcorner e \urcorner$ of the terms and formulas of $\mathcal{L}_{\mathrm{ring}}$ into $\mathbb{N}$ such that:

1. the sets of codes of terms, of formulas and of sentences of $\mathcal{L}_{\mathrm{ring}}$ are [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md);
2. the numeral coding function $n \mapsto \ulcorner t_n \urcorner$ from $\mathbb{N}$ to $\mathbb{N}$ is computable;
3. negation and substitution of a closed term for a variable are computable on codes: there are computable functions $\mathrm{Neg} : \mathbb{N} \to \mathbb{N}$ and $\mathrm{Sub} : \mathbb{N}^3 \to \mathbb{N}$ such that $\mathrm{Neg}(\ulcorner \varphi \urcorner) = \ulcorner \neg \varphi \urcorner$ for every $\mathcal{L}_{\mathrm{ring}}$-formula $\varphi$, and $\mathrm{Sub}(\ulcorner \varphi \urcorner, \ulcorner x \urcorner, \ulcorner u \urcorner) = \ulcorner \varphi(u/x) \urcorner$ for every $\mathcal{L}_{\mathrm{ring}}$-formula $\varphi$, every variable $x$ and every closed $\mathcal{L}_{\mathrm{ring}}$-term $u$, where $\varphi(u/x)$ is $\varphi$ with $u$ substituted for the free occurrences of $x$.

## Remarks

The formal statement also has functions that return the term, the formula or the sentence with a given code, and no value for the other numbers. It does not say that these functions are computable, and it does not say that the code of an expression can be computed from its syntactic structure. See [Effective Gödel numbering of the language of rings and its numerals](effective-godel-numbering-of-ring-language.md) for the lemma with this claim, for formulas built with $\neg$, $\to$ and $\forall$.

## Related topics

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 5.5, definition of Gödel numbers, Lemma 5.5.1, Lemma 5.5.2 and Lemma 5.5.3, pp. 94–95; Section 5.6, Lemma 5.6.3, p. 98.
