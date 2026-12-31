# Monotonicity of the language of a one-counter net in the initial counter

Let $\mathcal{A}$ be a [one-counter net](one-counter-nets-and-their-languages.md), let $c, c' \in \mathbb{N}$ with $c \le c'$, and let $\mathcal{L}(\mathcal{A}, c)$ and $\mathcal{L}(\mathcal{A}, c')$ be the languages of $\mathcal{A}$ from the initial counters $c$ and $c'$. Then

$$
\mathcal{L}(\mathcal{A}, c) \subseteq \mathcal{L}(\mathcal{A}, c').
$$

## Proof sketch

Take a run on a word $w$ from $(s_0, c)$ to an accepting state, where $s_0$ is the initial state, and add $c' - c$ to the counter value of each of its configurations. Two consecutive counter values keep their difference, and the values stay nonnegative. So this is a run on $w$ from $(s_0, c')$ to the same accepting state.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 2 (one-counter nets, runs and languages), with the numbering of that version.
