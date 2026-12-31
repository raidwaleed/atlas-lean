# An ∃-determinizable one-counter net that is not 0-determinizable

There is a one-counter net that is [$\exists$-determinizable](exists-determinizable-one-counter-nets.md) but not [$0$-determinizable](determinization-notions-for-one-counter-nets.md).

## Remarks

See [0- and ∃-determinizability of one-counter nets](zero-and-exists-determinizability-of-one-counter-nets.md) for the implication from $0$-determinizable to $\exists$-determinizable.

## Proof sketch

Let $\Sigma = \{\#, x, a, b\}$, and write $|w|_a$ and $|w|_b$ for the numbers of letters $a$ and $b$ in a word $w$. Let $K$ be the set of the words $x^m w$ with $m \ge 0$, $w \in \{a, b\}^\ast$, and $|w|_a \le m$ or $|w|_b \le m$. Write $\#K$ for the set of the words $\#u$ with $u \in K$.

Let $\mathcal{A}$ be the one-counter net over $\Sigma$ with the states $r, q, p_a, p_b, t$, the initial state $r$, the accepting states $q, p_a, p_b, t$ and these transitions:

- from $r$ to $q$: reading $\#$ with effect $0$;
- from $r$ to $t$: reading $\#$ with effect $-1$;
- from $t$ to $t$: reading any letter of $\Sigma$ with effect $0$;
- from $q$ to $q$: reading $x$ with effect $1$;
- from $q$ to $p_a$ and from $p_a$ to $p_a$: reading $a$ with effect $-1$, and reading $b$ with effect $0$;
- from $q$ to $p_b$ and from $p_b$ to $p_b$: reading $a$ with effect $0$, and reading $b$ with effect $-1$.

From $(q, 0)$, the net counts the letters $x$. At the first letter $a$ or $b$ it moves to $p_a$, where each $a$ costs $1$, or to $p_b$, where each $b$ costs $1$, this first letter included, as far as the counter allows. After it, the net can read only $a$ and $b$. So the words that are accepted from $(q, 0)$ are the words of $K$. From $(r, 0)$ the transition to $t$ cannot be taken, so $\mathcal{L}(\mathcal{A}, 0) = \#K$. From $(r, 1)$ it can be taken, so $\mathcal{L}(\mathcal{A}, 1)$ is the set of all words that begin with $\#$. A deterministic one-counter net with two states and effects $0$ accepts this set from counter $0$. So $\mathcal{A}$ is $\exists$-determinizable. It is not $0$-determinizable, by the following argument.

Suppose that a deterministic one-counter net $\mathcal{D}$ over $\Sigma$ has $\mathcal{L}(\mathcal{D}, 0) = \#K$, and let $n$ be the number of its states. For every $i \ge 0$ the word $\#x^n a^i$ contains no $b$, so it is in $\#K$, and $\mathcal{D}$ has a run on it from counter $0$. Since $\mathcal{D}$ is deterministic, this run is unique, and it is the beginning of the runs for larger $i$. Let $(u_i, v_i)$ be its last configuration. Two of the $n + 1$ states $u_0, \dots, u_n$ are equal, say $u_i = u_j$ with $0 \le i < j \le n$. Reading $a^{j-i}$ in the state $u_i$ leads back to $u_i$ and adds $v_j - v_i$ to the counter. This number is not negative, since otherwise the runs on the words $\#x^n a^{i + k(j-i)}$ would take the counter below $0$ for large $k$. So on each word $\#x^n a^{i + k(j-i)}$ with $k \ge 0$ the net $\mathcal{D}$ ends in the state $u_i$ with a counter value of at least $v_i$.

The word $\#x^n a^i b^{n+1}$ is in $\#K$, since $i \le n$. Hence reading $b^{n+1}$ leads from $(u_i, v_i)$ to an accepting state, and so it does from $(u_i, v)$ for every $v \ge v_i$. Therefore $\mathcal{D}$ accepts $\#x^n a^{i + k(j-i)} b^{n+1}$ for every $k \ge 0$. For $i + k(j-i) > n$ this word is not in $\#K$, a contradiction.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 3 (Lemma 2 with the separating examples), with the numbering of that version.
