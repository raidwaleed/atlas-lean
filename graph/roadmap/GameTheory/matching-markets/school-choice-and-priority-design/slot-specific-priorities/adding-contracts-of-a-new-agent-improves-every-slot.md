# Adding contracts of a new agent leaves every slot weakly better off

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), fix a branch $b$, and let $X_b$ be its set of contracts. The choice $C_b(Z)$ from a set $Z$ of contracts is computed slot by slot, in the order of precedence. Let $c_s(Z)$ be the contract, possibly null, assigned to slot $s$ in this computation; $C_b(Z)$ is the set of the real contracts among the $c_s(Z)$.

1. If $z \in Z$ is not in $C_b(Z)$, then $c_s(Z \setminus \{z\}) = c_s(Z)$ for every slot $s$ of $b$.
2. If $Y \subseteq X_b$ contains no contract of an agent $i$, and $W \subseteq X_b$ consists of contracts of $i$, then every slot $s$ of $b$ ranks $c_s(Y \cup W)$ weakly above $c_s(Y)$: the two are equal, or the priority of $s$ ranks $c_s(Y \cup W)$ strictly above $c_s(Y)$.

See [Slot assignments improve during the cumulative offer process](slot-assignments-improve-during-the-cumulative-offer-process.md) for a use of both parts.

## Proof sketch

Let $s^1, \dots, s^q$ be the slots of $b$ in order of precedence. Slot $s^\ell$ takes the best, under its priority, of its null contract and the contracts of $b$ in the given set whose agents were not used by $s^1, \dots, s^{\ell - 1}$.

*Part 1.* By induction on $\ell$, the slots before $s^\ell$ take the same contracts in both computations. So the sets available to $s^\ell$ differ at most by $z$. Slot $s^\ell$ does not take $z$ from $Z$, so it takes the same contract from both.

*Part 2.* Write $c_\ell = c_{s^\ell}(Y)$, $c'_\ell = c_{s^\ell}(Y \cup W)$, and $H_\ell, H'_\ell$ for the sets of agents used by the first $\ell$ slots in the two computations. By induction on $\ell$, $c'_\ell$ is weakly above $c_\ell$ and $H'_\ell \subseteq H_\ell \cup \{i\}$.

- $Y$ has no contract of $i$. So, by the inclusion for $\ell - 1$, every contract of $Y$ available to $s^\ell$ in the first computation is available in the second. Hence $c'_\ell$ is weakly above $c_\ell$.
- If $c'_\ell$ is a real contract whose agent is neither $i$ nor in $H_{\ell - 1}$, it was available in the first computation, so $c_\ell$ is weakly above it, and $c'_\ell = c_\ell$. In every case the inclusion persists.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Appendix, Lemma A.1 and Claims 2 and 5 (the slot-wise comparisons in the proofs of Lemmas 1 and A.2). <https://doi.org/10.3982/TE1839>
