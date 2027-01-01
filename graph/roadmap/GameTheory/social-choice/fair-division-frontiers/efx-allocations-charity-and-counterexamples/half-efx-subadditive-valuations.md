# One-half EFX exists for subadditive valuations

Let $N$ be a finite nonempty set of agents and $G$ a finite set of indivisible goods with decidable equality. The set $G$ may be empty. Each agent $i \in N$ has a valuation $v_i : 2^G \to \mathbb{R}_{\ge 0}$ that is monotone under inclusion, satisfies $v_i(\varnothing) = 0$ and is subadditive: for all $S,T \subseteq G$,

$$
v_i(S \cup T) \le v_i(S) + v_i(T).
$$

There is a complete $\tfrac12$-EFX allocation: pairwise disjoint bundles $X_i \subseteq G$ indexed by $i \in N$ with union $G$ such that for all $i,j \in N$ (including $i=j$) and every $g \in X_j$,

$$
v_i(X_i) \ge \tfrac12\,v_i(X_j \setminus \{g\}).
$$

When $X_j = \varnothing$, there is no good $g$ to check for that $j$.

## Informally uses

- [Envy-cycle rotation preserves EFX and weakly improves every agent](envy-cycle-rotation-preserves-efx.md)

## Proof sketch

Start with empty bundles. Keep a partial $\tfrac12$-EFX allocation and eliminate envy cycles by rotating bundles. Each rotation strictly improves the participants' values, so finiteness ensures termination, leaving an unenvied agent. Rotations do not lower anyone's value for their own bundle or change the collection of bundles, so the $\tfrac12$-EFX inequalities persist (Lemma 6.1). Tentatively give a pool good $g$ to an unenvied agent $j$. If this causes agent $i$ to violate $\tfrac12$-EFX towards $j$, then $v_i(X_j)\le v_i(X_i)$ before the move. By monotonicity and subadditivity, $2v_i(X_i)<v_i(X_j\cup\{g\})\le v_i(X_j)+v_i(\{g\})$, so $v_i(\{g\})>v_i(X_i)$. Give $g$ to $i$ alone instead and put $i$'s old bundle back in the pool. Comparisons made by $i$ cannot worsen, and removing the only good from $i$'s new bundle leaves value zero.

The sum of own-bundle values never falls. A round that leaves that sum unchanged removes a good from the pool without returning a bundle. There are only finitely many partial allocations, so this lexicographic progress forces the pool to become empty.

## Sources

- B. Plaut, T. Roughgarden, "Almost Envy-Freeness with General Valuations", SODA 2018; SIAM Journal on Discrete Mathematics 34(2) (2020); numbering of arXiv:1707.04769v3: §2, and §6, Lemma 6.1, Algorithm 3 and Theorem 6.1 (pp. 22–24).
