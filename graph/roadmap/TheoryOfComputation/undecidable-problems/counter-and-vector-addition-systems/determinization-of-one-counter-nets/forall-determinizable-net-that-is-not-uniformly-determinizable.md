# A ∀-determinizable one-counter net that is not uniformly determinizable

There is a one-counter net that is [$\forall$-determinizable](forall-determinizable-one-counter-nets.md) but not [uniformly determinizable](uniformly-determinizable-one-counter-nets.md).

## Remarks

See [Uniform and ∀-determinizability of one-counter nets](uniform-and-forall-determinizability-of-one-counter-nets.md) for the implication from uniformly determinizable to $\forall$-determinizable.

## Proof sketch

Write $|w|_a$ and $|w|_b$ for the numbers of letters $a$ and $b$ in a word $w$ over $\{a, b\}$. Let $\mathcal{A}$ be the one-counter net over $\{a, b\}$ with the states $q, p_a, p_b$, all of them accepting, the initial state $q$ and these transitions:

- from $q$ to $p_a$ and from $p_a$ to $p_a$: reading $a$ with effect $-1$, and reading $b$ with effect $0$;
- from $q$ to $p_b$ and from $p_b$ to $p_b$: reading $a$ with effect $0$, and reading $b$ with effect $-1$.

At the first letter the net moves to $p_a$, where each $a$ costs $1$, or to $p_b$, where each $b$ costs $1$, this first letter included, as far as the counter allows. So for every $c \in \mathbb{N}$

$$
\mathcal{L}(\mathcal{A}, c) = \{w \in \{a, b\}^\ast : |w|_a \le c \text{ or } |w|_b \le c\}.
$$

For a fixed $c$, a deterministic finite automaton accepts this language: it counts the letters $a$ and the letters $b$, each up to $c + 1$. Read as a deterministic one-counter net with effects $0$, it accepts the language from counter $0$. So $\mathcal{A}$ is $\forall$-determinizable.

Suppose that a deterministic one-counter net $\mathcal{D}$ over $\{a, b\}$ has $\mathcal{L}(\mathcal{D}, c) = \mathcal{L}(\mathcal{A}, c)$ for every $c \in \mathbb{N}$. Let $n$ be the number of its states, and take $c = n$. For every $i \ge 0$ the word $a^i$ contains no $b$, so it is in $\mathcal{L}(\mathcal{A}, n)$, and $\mathcal{D}$ has a run on it from counter $n$. Since $\mathcal{D}$ is deterministic, this run is unique, and it is the beginning of the runs for larger $i$. Let $(u_i, v_i)$ be its last configuration. Two of the $n + 1$ states $u_0, \dots, u_n$ are equal, say $u_i = u_j$ with $0 \le i < j \le n$. Reading $a^{j-i}$ in the state $u_i$ leads back to $u_i$ and adds $v_j - v_i$ to the counter. This number is not negative, since otherwise the runs on the words $a^{i + k(j-i)}$ would take the counter below $0$ for large $k$. So on each word $a^{i + k(j-i)}$ with $k \ge 0$ the net $\mathcal{D}$ ends in the state $u_i$ with a counter value of at least $v_i$.

The word $a^i b^{n+1}$ is in $\mathcal{L}(\mathcal{A}, n)$, since $i \le n$. Hence reading $b^{n+1}$ leads from $(u_i, v_i)$ to an accepting state, and so it does from $(u_i, v)$ for every $v \ge v_i$. Therefore $\mathcal{D}$ accepts $a^{i + k(j-i)} b^{n+1}$ from counter $n$ for every $k \ge 0$. For $i + k(j-i) > n$ this word is not in $\mathcal{L}(\mathcal{A}, n)$, a contradiction.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 3 (Lemma 2 with the separating examples), with the numbering of that version.
