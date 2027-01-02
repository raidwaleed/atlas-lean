# One-counter nets and their languages

A *one-counter net* is a [counter net](../primality-of-counter-nets/counter-net.md) with one counter and one initial state, that is, a tuple $\mathcal{A} = (\Sigma, Q, s_0, \delta, F)$ with a finite alphabet $\Sigma$, a finite set $Q$ of states, an initial state $s_0 \in Q$, a finite set $\delta \subseteq Q \times \Sigma \times \mathbb{Z} \times Q$ of transitions and a set $F \subseteq Q$ of accepting states. The integer $d$ is the *effect* of the transition $(s, \sigma, d, s')$.

A *configuration* is a pair $(s, v) \in Q \times \mathbb{N}$ of a state and a counter value. There is a step $(s, v) \xrightarrow{\sigma} (s', v + d)$ for each transition $(s, \sigma, d, s') \in \delta$ with $v + d \ge 0$. In particular, there are no zero tests: a transition that can be taken from $(s, v)$ can also be taken from $(s, v')$ for every $v' \ge v$. A [run](../primality-of-counter-nets/is-run.md) of $\mathcal{A}$ on a word $\sigma_1 \cdots \sigma_n$, where $n \ge 0$, is a sequence of configurations $(q_0, v_0), \dots, (q_n, v_n)$ with a step $(q_{i-1}, v_{i-1}) \xrightarrow{\sigma_i} (q_i, v_i)$ for every $i$ with $1 \le i \le n$.

For $c \in \mathbb{N}$, the *language* $\mathcal{L}(\mathcal{A}, c)$ of $\mathcal{A}$ from the initial counter $c$ is the set of the words $w \in \Sigma^\ast$ for which $\mathcal{A}$ has a run on $w$ that starts in $(s_0, c)$ and ends in a configuration $(q, v)$ with $q \in F$. The final counter value $v$ is arbitrary.

## Remarks

As an input of a computation, a one-counter net is given by its finite tables, with each effect $d$ written as an integer. This is not part of the definition.

See [Monotonicity of the language of a one-counter net in the initial counter](monotonicity-of-the-language-in-the-initial-counter.md) for the languages from two initial counters, [Deterministic counter net](../primality-of-counter-nets/is-deterministic.md) for deterministic nets, and [0-determinizable one-counter nets](determinization-notions-for-one-counter-nets.md) for nets that have an equivalent deterministic net from counter $0$. See [One-counter automata and one-counter nets](../../extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md) for one-counter nets that may also have transitions without a letter and that accept in one final configuration.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 2 (one-counter nets, runs and languages), with the numbering of that version.
