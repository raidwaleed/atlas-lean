# Embeddings of a structure correspond to models of its atomic diagram

Let $L$ be a first-order language with equality, and let $M$ and $N$ be $L$-structures with nonempty universes, that is, nonempty sets, each with an [interpretation of $L$](first-order-structures/interpreting-a-first-order-language.md). Let $L(M)$ be the language $L$ with a new constant symbol $c_a$ for each $a \in M$, different elements having different symbols. The *atomic diagram* $\mathrm{Diag}(M)$ of $M$ is the set of all $L(M)$-sentences that are atomic or the negation of an atomic sentence and that are true in $M$ when each $c_a$ denotes $a$.

An *embedding* of $M$ into $N$ is an injective map $f : M \to N$ such that, for all $a_1, \dots, a_n \in M$, where $n$ is the arity of the symbol,

$$
f(F^M(a_1, \dots, a_n)) = F^N(f(a_1), \dots, f(a_n))
$$

for every function symbol $F$ of $L$ (for $n = 0$: every constant symbol), and $(a_1, \dots, a_n) \in P^M$ if and only if $(f(a_1), \dots, f(a_n)) \in P^N$ for every relation symbol $P$ of $L$.

Let $f : M \to N$ be a map, and let $N_f$ be the $L(M)$-structure that is $N$ with $c_a$ denoting $f(a)$ for each $a \in M$. Then $f$ is an embedding if and only if $N_f$ is a model of $\mathrm{Diag}(M)$. In particular, $M$ can be embedded into $N$ if and only if $N$ can be expanded to a model of $\mathrm{Diag}(M)$ by a choice of values for the symbols $c_a$.

## Expansion

If $f$ is an embedding, then by induction on terms $f$ maps the value in $M$ of each closed $L(M)$-term to its value in $N_f$, so $M$, with each $c_a$ denoting $a$, and $N_f$ satisfy the same atomic $L(M)$-sentences. Conversely, the sentences $\neg \, c_a = c_b$ for $a \ne b$, the sentences $F(c_{a_1}, \dots, c_{a_n}) = c_b$ for $b = F^M(a_1, \dots, a_n)$, and the sentences $P(c_{a_1}, \dots, c_{a_n})$ or their negations, whichever are true in $M$, say one after the other what an embedding has to satisfy. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Marker's book for the lemma on the diagram of a structure and embeddings, compare the statement with it and give the place.

## Depends on

- [Interpreting a first-order language](first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

None.

## Sources

- D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002 (not read; unverified).
