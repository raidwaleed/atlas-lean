# Variable renaming of a binary decision diagram

Variables are natural numbers, and an assignment is a map $\mathbb{N} \to \mathrm{Bool}$. Let $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ be two disjoint lists of variables of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct. Let $t$ be a [binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) whose [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval}$ depends only on $\{v_1, \dots, v_k\}$, that is, $t.\mathrm{eval}(\sigma) = t.\mathrm{eval}(\tau)$ whenever the assignments $\sigma$ and $\tau$ agree on $\{v_1, \dots, v_k\}$.

A binary decision diagram $r$ is called a *simultaneous variable renaming* of $t$ from $\bar v$ to $\bar w$ when $r$ is a [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) and

$$
r.\mathrm{eval}(\sigma) = t_{\bar v \to \bar w}(\sigma) \qquad \text{for every assignment } \sigma : \mathbb{N} \to \mathrm{Bool},
$$

where $t_{\bar v \to \bar w}$ is the [simultaneously renamed switching function](renamed-switching-function-of-a-bdd.md) of $t$. Such a diagram is denoted by $\mathrm{rename}(\bar v, \bar w, t)$.

See [Correctness of BDD variable renaming](correctness-of-bdd-variable-renaming.md) for existence and uniqueness, under the hypotheses stated there.

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slide 34/47 (universality and canonicity of ROBDDs: every switching function on a finite variable set has a unique ROBDD up to isomorphism).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables $x_i$ into disjoint distinct primed copies $x'_i$).
