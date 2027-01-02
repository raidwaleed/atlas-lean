# Büchi automata for the suffixes at marked positions

Let $\mathcal B$ be a nondeterministic [Büchi automaton](../emptiness-of-b-chi-automata/mem-language-iff.md) over an alphabet $\Sigma$ with a finite number $N$ of states. Read an infinite word over $\Sigma\times\{0,1\}$ as a pair $(w,t)$ of a word $w=w_0w_1\cdots$ over $\Sigma$ and a word $t=t_0t_1\cdots$ of marks, and write $w[i..]=w_iw_{i+1}\cdots$ for the suffixes of $w$.

1. There is a nondeterministic Büchi automaton over $\Sigma\times\{0,1\}$ with at most $4^{N+1}$ states that accepts $(w,t)$ if and only if $\mathcal B$ accepts $w[i..]$ for every $i$ with $t_i=1$.
2. There is a nondeterministic Büchi automaton over $\Sigma\times\{0,1\}$ with at most $(4(2N+3))^{N+1}$ states that accepts $(w,t)$ if and only if $\mathcal B$ rejects $w[i..]$ for every $i$ with $t_i=1$.

## Depends on

- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Alternating Büchi automata](../alternating-automata/alternating-buchi-automata.md), for item 1
- [Miyano–Hayashi theorem](../alternating-automata/miyano-hayashi-theorem.md), for the number of states in item 1
- [States of the rank-based Büchi complement](rank-state.md), for the number of states in item 2
- [The rank-based complement accepts exactly the rejected words](language-rank-complement.md), for item 2

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
