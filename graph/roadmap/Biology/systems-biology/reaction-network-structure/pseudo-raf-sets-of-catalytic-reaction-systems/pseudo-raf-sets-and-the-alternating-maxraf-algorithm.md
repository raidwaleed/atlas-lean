# Pseudo-RAF sets and the alternating maxRAF algorithm

**Setting.** A catalytic reaction system (CRS) is $Q = (X, \mathcal R, C, F)$: a finite set $X$ of molecule types, a finite set $\mathcal R$ of reactions, a catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. Each $r \in \mathcal R$ has a set $\rho(r) \subseteq X$ of reactants and a set $\pi(r) \subseteq X$ of products, and for $\mathcal R' \subseteq \mathcal R$ let $\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$. The **closure** $\mathrm{cl}_{\mathcal R'}(F)$ is the smallest subset of $X$ that contains $F$ and contains $\pi(r)$ whenever it contains $\rho(r)$, for $r \in \mathcal R'$.

- A nonempty $\mathcal R' \subseteq \mathcal R$ is an **RAF** when every $r \in \mathcal R'$ has $\rho(r) \subseteq \mathrm{cl}_{\mathcal R'}(F)$ and some catalyst $x$ with $(x, r) \in C$ and $x \in \mathrm{cl}_{\mathcal R'}(F)$.
- A set $\mathcal R' \subseteq \mathcal R$, possibly empty, is a **pseudo-RAF (pRAF)** when every $r \in \mathcal R'$ has $\rho(r) \subseteq F \cup \pi(\mathcal R')$ and some catalyst in $F \cup \pi(\mathcal R')$.

For $\mathcal R' \subseteq \mathcal R$ let

$$
\begin{aligned}
f(\mathcal R') &= \{ r \in \mathcal R' : \rho(r) \cup \{x\} \subseteq \mathrm{cl}_{\mathcal R'}(F) \text{ for some } (x,r) \in C \},\\
p(\mathcal R') &= \{ r \in \mathcal R' : \rho(r) \cup \{x\} \subseteq F \cup \pi(\mathcal R') \text{ for some } (x,r) \in C \},
\end{aligned}
$$

and let $\mathrm{fix}_p(\mathcal R')$ be the set obtained by applying $p$ to $\mathcal R'$ as many times as $\mathcal R'$ has elements.

**Lemma.**

1. The RAFs of $Q$ are exactly its nonempty pRAFs $\mathcal R'$ with $\mathrm{cl}_{\mathcal R'}(F) = F \cup \pi(\mathcal R')$.
2. The union of every finite family of pRAFs is a pRAF, and $Q$ has exactly one maximum pRAF, that is, a pRAF that contains every pRAF. It can be empty.
3. The maps $f$ and $p$ are monotone: $\mathcal R_1 \subseteq \mathcal R_2$ implies $f(\mathcal R_1) \subseteq f(\mathcal R_2)$ and $p(\mathcal R_1) \subseteq p(\mathcal R_2)$.

**Theorem (alternating algorithm).** Set $\mathcal R_0 = \mathcal R$ and $\mathcal R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$ for $k \ge 0$. There is a first $k$ with $f(\mathcal R_k) = \mathcal R_k$ or $\mathcal R_k = \emptyset$, and it satisfies $k \le |\mathcal R|$ and $\mathcal R_k = \mathcal R_{|\mathcal R|}$. For this $k$, if $Q$ has an RAF, then $\mathcal R_k$ is the maximum RAF (maxRAF) of $Q$, that is, an RAF that contains every RAF; if $Q$ has no RAF, then $\mathcal R_k = \emptyset$.

See [Horn formula for the maximum pseudo-RAF](horn-formula-for-the-maximum-pseudo-raf.md) for a computation of the maximum pRAF, and [RAF sets and the maxRAF algorithm](autocatalytic-sets-and-raf-theory/raf-sets-and-the-maxraf-algorithm.md) for the iteration of $f$ alone.

## Remarks

- The set $\mathrm{fix}_p(\mathcal R')$ is a fixed point of $p$, since each application of $p$ either changes nothing or removes a reaction.
- By monotonicity $\mathcal R_k \subseteq f^k(\mathcal R)$ for all $k$. So the alternating sequence reaches the maxRAF, or $\emptyset$ when there is no RAF, at an index that is at most the first index at which the iteration of $f$ alone does.

These remarks are not part of the formal statement.

## Proof sketch

Lemma. (1) One has $\mathrm{cl}_{\mathcal R'}(F) \subseteq F \cup \pi(\mathcal R')$, so an RAF satisfies the pRAF conditions. Its reactions have their reactants in the closure, hence also their products, so the two sets are equal. Conversely, when the two sets are equal, the two conditions coincide. (2) If $\mathcal R_i$ is one of the sets, then $F \cup \pi(\mathcal R_i) \subseteq F \cup \pi(\bigcup_j \mathcal R_j)$; the maximum pRAF is the union of all pRAFs. (3) Closures and product sets grow with $\mathcal R'$.

Theorem. An RAF $\mathcal R'$ is a fixed point of both $f$ and $p$, so by monotonicity $\mathcal R' \subseteq \mathcal R_k$ for all $k$. The sequence decreases. If $\mathcal R_{k+1} = \mathcal R_k$, then $\mathrm{fix}_p(\mathcal R_k) = \mathcal R_k$ and $f(\mathcal R_k) = \mathcal R_k$; so before the first stopping index every step removes a reaction, and that index is at most $|\mathcal R|$. A nonempty set with $f(\mathcal R_k) = \mathcal R_k$ is an RAF, and it contains every RAF. So without an RAF the sequence stops at $\emptyset$. The sequence is constant from the stopping index on, because $\mathcal R_k$ is then $\emptyset$ or an RAF, and so a fixed point of both $f$ and $p$.

## Sources

- W. Hordijk, J. I. Smith, M. Steel, "Algorithms for detecting and analysing autocatalytic sets", Algorithms for Molecular Biology (2015), section "Pseudo-RAFs and their use in a modified RAF algorithm" (Definition, Lemma 1, Lemma 2, Theorem 1), <https://doi.org/10.1186/s13015-015-0042-8>, PMCID PMC4428007.
