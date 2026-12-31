# Two-counter machines with a halting state

Let $m \ge 2$ and $\mathbb Z_+ = \{0, 1, 2, \dots\}$. A *two-counter machine with a halting state* has the states $1, \dots, m$, the initial state $1$, the halting state $m$ and two counters with values in $\mathbb Z_+$. It is given by a next-state function and a counter-change function

$$
\alpha : \{1, \dots, m-1\} \times \{0, 1\}^2 \to \{1, \dots, m\}, \qquad
\delta = (\delta_1, \delta_2) : \{1, \dots, m-1\} \times \{0, 1\}^2 \to \{-1, 0, 1\}^2,
$$

such that $\delta_k(s, \varepsilon) \ne -1$ whenever $\varepsilon_k = 0$ ($k = 1, 2$). A *configuration* is a triple $(s, z_1, z_2) \in \{1, \dots, m\} \times \mathbb Z_+^2$. A configuration with $s \ne m$ has the *successor*

$$
\bigl(\alpha(s, \varepsilon),\ z_1 + \delta_1(s, \varepsilon),\ z_2 + \delta_2(s, \varepsilon)\bigr),
\qquad \varepsilon_k = 1 \text{ if } z_k > 0, \quad \varepsilon_k = 0 \text{ if } z_k = 0,
$$

so the step depends on the state and on which counters are zero, and a counter that is zero is never decreased. A configuration in state $m$ has no successor.

The *run* of the machine is the sequence of configurations $(s^t, z_1^t, z_2^t)$, $t = 0, 1, 2, \dots$, that starts at $(1, 0, 0)$, in which each later configuration is the successor of the one before, and which stops at the first configuration in state $m$; it is infinite if no configuration of it is in state $m$. The *halting time* of the machine is

$$
T = \min\{t \ge 1 : s^t = m\} \in \{1, 2, \dots\} \cup \{\infty\},
$$

with $T = \infty$ if the run is infinite; $T \ge 1$ because the initial state $1$ is not the halting state. The machine *halts* if $T < \infty$.

## Related topics

- [Stability of counter machines is undecidable](../../../equivalence-of-models/counter-machines/stability-of-counter-machines-is-undecidable.md), whose counter machines change at most one counter in a step and have no halting state.

## Depends on

None.

## Proof depends on

None.

## Expansion

Compare the definition with the counter machines of Section 4 of Gamarnik's paper.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 4, in the numbering of arXiv:math/0204268v1 (not read; unverified), for counter machines.

The form with a single halting state is chosen here.
