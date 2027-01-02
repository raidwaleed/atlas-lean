# Simultaneously renamed switching function of a binary decision diagram

Variables are natural numbers, and an assignment is a map $\mathbb{N} \to \mathrm{Bool}$. Let $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ be two disjoint lists of variables of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct. Let $t$ be a [binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) whose [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval}$ depends only on $\{v_1, \dots, v_k\}$, that is, $t.\mathrm{eval}(\sigma) = t.\mathrm{eval}(\tau)$ whenever the assignments $\sigma$ and $\tau$ agree on $\{v_1, \dots, v_k\}$.

The *simultaneously renamed switching function* $t_{\bar v \to \bar w} : (\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$ is defined by

$$
t_{\bar v \to \bar w}(\sigma) = t.\mathrm{eval}\bigl(\sigma_{\bar v \leftarrow \bar w}\bigr),
$$

where $\sigma_{\bar v \leftarrow \bar w}$ is the [renamed assignment](renamed-assignment.md).

See [Variable renaming of a binary decision diagram](variable-renaming-of-a-bdd.md).

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables $x_i$ into disjoint distinct primed copies $x'_i$).
