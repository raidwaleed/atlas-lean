# House allocation and trading-cycles mechanisms

Let $I$ be a nonempty finite set of agents and $H$ a set of houses. Each agent $i$ has a strict preference $\succ_i$ over $H$, that is, a strict total order. A *submatching* is a one-to-one map $\sigma : J \to H$ from some $J \subseteq I$; $I_\sigma$ and $H_\sigma$ are its matched agents and houses, and $\bar I_\sigma = I \setminus I_\sigma$, $\bar H_\sigma = H \setminus H_\sigma$ the unmatched ones. Submatchings are ordered by inclusion of their graphs. A *matching* is a submatching with $I_\sigma = I$, and $\bar{\mathcal M}$ denotes the submatchings that are not matchings. A *mechanism* $\varphi$ maps each profile $\succ$ of preferences to a matching $\varphi(\succ)$; write $\varphi_i(\succ)$ for the house of agent $i$.

A *structure of control rights* assigns to every $\sigma \in \bar{\mathcal M}$ and every $h \in \bar H_\sigma$ an agent $c_\sigma(h) \in \bar I_\sigma$ who *controls* $h$ at $\sigma$, together with a type $b_\sigma(h) \in \{\text{ownership}, \text{brokerage}\}$. The agent *owns* $h$ if the type is ownership and *brokers* $h$ otherwise. It is *consistent* if it satisfies the following.

- (R1) At each $\sigma$ at most one house is brokered.
- (R2) If $i$ is the only unmatched agent at $\sigma$, then $i$ owns all unmatched houses.
- (R3) An agent who brokers a house at $\sigma$ controls no other house at $\sigma$.
- For submatchings $\sigma \subsetneq \sigma' \in \bar{\mathcal M}$ and an agent $i \in \bar I_{\sigma'}$ who owns $h \in \bar H_{\sigma'}$ at $\sigma$, requirements R4–R6 hold.
    - (R4) $i$ owns $h$ at $\sigma'$.
    - (R5) If $i'$ brokers $h'$ at $\sigma$ with $i' \in \bar I_{\sigma'}$ and $h' \in \bar H_{\sigma'}$, then $i'$ brokers $h'$ at $\sigma'$ or $i$ owns $h'$ at $\sigma'$.
    - (R6) If an agent $i' \in \bar I_{\sigma'}$ with $i' \ne i$ controls $h' \in \bar H_{\sigma'}$ at $\sigma$, then $i'$ owns $h$ at $\sigma \cup \{(i, h')\}$.

The *trading-cycles algorithm* for a structure of control rights starts from $\sigma_0 = \emptyset$. In round $r$, if all agents are matched at $\sigma_{r-1}$, then $\sigma_r = \sigma_{r-1}$. Otherwise every unmatched house points to the agent who controls it at $\sigma_{r-1}$. An unmatched agent who brokers a house points to his most preferred house among the houses owned at $\sigma_{r-1}$; every other unmatched agent points to his most preferred unmatched house. An agent for whom there is no such most preferred house points to none. Each agent in a cycle of this pointing receives the house he points to, and $\sigma_r$ adds these pairs to $\sigma_{r-1}$.

A mechanism $\varphi$ is a *trading-cycles mechanism* if there is a consistent structure of control rights such that, for every profile $\succ$, the algorithm run for $|I|$ rounds matches each agent $i$ to $\varphi_i(\succ)$.

See [Pareto-efficient house allocation mechanism](pareto-efficient-house-allocation-mechanism.md) and [Group strategy-proof house allocation mechanism](group-strategy-proof-house-allocation-mechanism.md).

## Remarks

The source's claims beyond the statement above. Let $H$ be finite with $|H| > |I|$, and let the structure satisfy R1–R3. Then, in each round that starts with an unmatched agent, each unmatched agent and each unmatched house points to exactly one object of the other kind, a cycle exists, the cycles are disjoint, and at least one pair is matched. So the algorithm matches all agents.

The following is derived here: in that case $|I|$ rounds suffice, since each round that starts with an unmatched agent matches at least one agent. With no agents, the definition above would hold trivially for the empty mechanism; the statement asks for at least one agent.

## Sources

- Marek Pycia and M. Utku Ünver, "Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12 (2017), 287–329, Section 2 and Definitions 2–3 with requirements R1–R6 and the algorithm (Section 3.3), under the source's simplifying assumption |H| > |I|. Requirement R6 is stated here with the condition $i' \ne i$. <https://doi.org/10.3982/TE2201>
