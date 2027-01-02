# Duplicates, weak independence and strong richness

Let $S$ be a nonempty set, $\mathcal A$ the collection of finite subsets of $S$, $\mathcal A_+ = \mathcal A \setminus \{\emptyset\}$, $AB = A \cup B$, and $\rho$ a random choice rule on $\mathcal A$, with $\rho_s(A) = \rho(\{s\}, A)$, as on the page [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md).

*Duplicates and overlap.* For $A, B, C, D \in \mathcal A$:

- $A$ and $B$ are *duplicates*, $A \sim B$, if $\rho_s(AC) = \rho_s(BC)$ for every $C \in \mathcal A$ with $AB \cap C = \emptyset$ and every $s \in C$.
- $A$ and $B$ are *non-overlapping*, $A \perp B$, if $A \sim A'$ and $B \sim B'$ imply $A' \cap B' = \emptyset$ for all $A', B' \in \mathcal A$.
- $B$ is *fine* if for every $A \sim B$ and every partition $\{A_1, \dots, A_n\}$ of $A$ there is a partition $\{B_1, \dots, B_n\}$ of $B$ with $B_i \sim A_i$ for all $i$. Let $\mathcal M$ be the set of fine sets.

*Axioms.*

- *Elimination of duplicates*: $A \sim B' \subseteq B \perp C$ and $s \in C$ imply $\rho_s(BC) = \rho_s(ABC)$.
- *Weak independence*: if $C, D \in \mathcal A_+$ and $AB \perp CD$, then $\rho(A, AC) \ge \rho(B, BC)$ implies $\rho(A, AD) \ge \rho(B, BD)$.
- *Strong richness*: for every $A \in \mathcal A_+$, $C \in \mathcal A$ and $\delta \in (0, 1)$ there are (i) $B \in \mathcal A$ with $B \perp C$ and $\rho(A, AB) = \delta$, and (ii) $D \in \mathcal M$ with $D \cap C = \emptyset$ and $D \sim A$.

See also [Attribute rules](attribute-rules.md).

## Depends on

- [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md)

## Proof depends on

None.

## Sources

- F. Gul, P. Natenzon and W. Pesendorfer, "Random choice as behavioral optimization", *Econometrica* 82(5) (2014), 1873–1912, <https://doi.org/10.3982/ECTA10621>, Section 3: duplicates, non-overlapping sets, elimination of duplicates, weak independence, fine sets and strong richness, pp. 1879–1882.
