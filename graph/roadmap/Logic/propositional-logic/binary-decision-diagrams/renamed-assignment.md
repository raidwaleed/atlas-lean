# Renamed assignment for two lists of variables

Variables are natural numbers, and an assignment is a map $\mathbb{N} \to \mathrm{Bool}$. Let $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ be two disjoint lists of variables of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct. For an assignment $\sigma$, the *renamed assignment* $\sigma_{\bar v \leftarrow \bar w} : \mathbb{N} \to \mathrm{Bool}$ is defined by

$$
\sigma_{\bar v \leftarrow \bar w}(v_i) = \sigma(w_i) \quad (1 \le i \le k), \qquad \sigma_{\bar v \leftarrow \bar w}(u) = \sigma(u) \quad (u \notin \{v_1, \dots, v_k\}).
$$

See [Simultaneously renamed switching function of a binary decision diagram](renamed-switching-function-of-a-bdd.md).

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables $x_i$ into disjoint distinct primed copies $x'_i$).
