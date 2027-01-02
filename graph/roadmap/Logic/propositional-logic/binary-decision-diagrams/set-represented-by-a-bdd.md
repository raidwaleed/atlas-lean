# Binary decision diagram representing a set

Let $S$ be a set, let $n \in \mathbb{N}$, let $\mathrm{enc} : S \to \{0, 1\}^n$ be a function, and let $\bar v = (v_1, \dots, v_n)$ be a list of natural numbers, which are used as variables. Neither finiteness of $S$, injectivity of $\mathrm{enc}$ nor distinctness of the entries of $\bar v$ is required. Identifying $\mathrm{false}$ with $0$ and $\mathrm{true}$ with $1$, write $\sigma(\bar v) = (\sigma(v_1), \dots, \sigma(v_n)) \in \{0, 1\}^n$ for any assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$. When $n = 0$, $\{0, 1\}^0$ consists of the single empty bit vector.

A [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) $B$ *represents a subset* $A \subseteq S$ (with respect to $\mathrm{enc}$ and $\bar v$) if its [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $B.\mathrm{eval}$ depends only on $\{v_1, \dots, v_n\}$, that is, $B.\mathrm{eval}\,\sigma = B.\mathrm{eval}\,\tau$ for all assignments $\sigma, \tau$ with $\sigma(\bar v) = \tau(\bar v)$, and, for every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

$$
B.\mathrm{eval}\,\sigma = \mathrm{true} \iff \exists s \in A,\ \sigma(\bar v) = \mathrm{enc}(s).
$$

In particular, $B.\mathrm{eval}\,\sigma = \mathrm{false}$ whenever $\sigma(\bar v) \notin \mathrm{enc}(S)$. This is not part of the formal statement.

See [BDD encoding of a Kripke structure](../../temporal-logic/model-checking-and-infinite-state-verification/model-checking-algorithms/bdd-encoding-of-a-finite-kripke-structure.md).

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 7/47-8/47 (injective bit-vector encoding, pseudo-states, characteristic functions $\chi_T$ and $\Delta$).
