# The description logic ALCSCC

Let $N_C$ and $N_R$ be disjoint sets of concept names and role names.

*Constraints.* Set terms are built from set variables and the constants $\emptyset$ and $\mathcal U$ by $\cap$, $\cup$ and complement. Presburger expressions are $n_0 + n_1 |s_1| + \cdots + n_k |s_k|$ with $n_i \in \mathbb N$ and set terms $s_i$. Set constraints are $s \subseteq t$ and $s = t$ for set terms $s$ and $t$, and numerical constraints are $\ell = \ell'$, $\ell < \ell'$ and $n \mid \ell$ for Presburger expressions $\ell$ and $\ell'$ and $n \in \mathbb N$.

*Concepts.* Concepts are built from concept names by $\neg$, $\sqcap$ and *successor restrictions* $\mathrm{succ}(\mathit{con})$, where $\mathit{con}$ is a set or numerical constraint whose set variables are role names and concepts.

*Interpretations.* An interpretation $\mathcal I$ has a nonempty domain $\Delta^{\mathcal I}$, a set $A^{\mathcal I} \subseteq \Delta^{\mathcal I}$ for each concept name $A$ and a relation $r^{\mathcal I} \subseteq \Delta^{\mathcal I} \times \Delta^{\mathcal I}$ for each role name $r$. Write $r^{\mathcal I}(d) = \{e : (d, e) \in r^{\mathcal I}\}$. The interpretation must be *finitely branching*: for each $d \in \Delta^{\mathcal I}$ the set $\mathrm{ars}^{\mathcal I}(d) = \bigcup_{r \in N_R} r^{\mathcal I}(d)$ of all role successors of $d$ is finite.

*Semantics.* The extension $C^{\mathcal I} \subseteq \Delta^{\mathcal I}$ of a concept $C$ is defined by recursion on $C$. For a concept name it is the given set, $(\neg C)^{\mathcal I} = \Delta^{\mathcal I} \setminus C^{\mathcal I}$ and $(C \sqcap D)^{\mathcal I} = C^{\mathcal I} \cap D^{\mathcal I}$. Each $d \in \Delta^{\mathcal I}$ induces the assignment $\sigma_d$ with

$$
\sigma_d(\mathcal U) = \mathrm{ars}^{\mathcal I}(d), \qquad \sigma_d(r) = r^{\mathcal I}(d), \qquad \sigma_d(C) = C^{\mathcal I} \cap \mathrm{ars}^{\mathcal I}(d)
$$

for role names $r$ and concepts $C$, and $d \in \mathrm{succ}(\mathit{con})^{\mathcal I}$ if and only if $\sigma_d$ is a solution of $\mathit{con}$. That is, $\mathit{con}$ holds when its set variables have these values, complements are taken in $\sigma_d(\mathcal U)$, $|s|$ is the number of elements of the value of $s$, and $n \mid \ell$ means that the value of $\ell$ is an integer multiple of $n$.

See [Set Term](set-term.md), and [Concept](../../alc-description-logic/concept.md) and [Interpretation](../../alc-description-logic/interpretation.md) for the description logic ALC.

## Remarks

The source's claims beyond the statement above.

*TBoxes.* A *TBox* is a finite set of concept inclusions $C \sqsubseteq D$. It is *consistent* if some finitely branching interpretation satisfies $C^{\mathcal I} \subseteq D^{\mathcal I}$ for all its inclusions.

*QFBAPA.* The constraints above belong to the logic QFBAPA (quantifier-free Boolean algebra with Presburger arithmetic). In QFBAPA a Presburger expression $n_0 + n_1 t_1 + \cdots + n_k t_k$ may also have integer variables among the $t_i$. A QFBAPA formula is a Boolean combination of set and numerical constraints, and a solution assigns a finite set to $\mathcal U$, subsets of it to set variables and integers to integer variables. Satisfiability of QFBAPA formulas is NP-complete (not read; unverified).

*Relation to ALC.* ALCSCC extends the description logic ALC. The existential restriction $\exists r.C$ is expressible: $\exists r.C = \mathrm{succ}(|r \cap C| \ge 1)$, where $|r \cap C| \ge 1$ stands for $0 < |r \cap C|$. For distinct role names $\mathit{own}$ and $\mathit{child}$ and distinct concept names $\mathit{Car}$ and $\mathit{Human}$, no first-order formula with one free variable defines the extension of $\mathrm{succ}(|\mathit{own} \cap \mathit{Car}| = |\mathit{child} \cap \mathit{Human}|)$ in all finitely branching interpretations (not read; unverified). Consistency of ALCSCC TBoxes is EXPTIME-complete, as it is for ALC (not read; unverified).

*Extensions.* $\mathcal{SSCC}$ adds to ALCSCC *transitivity axioms* $\mathrm{trans}(r)$ requiring $r^{\mathcal I}$ to be transitive. An $\mathcal{SSCC}$ TBox consists of finitely many concept inclusions and finitely many transitivity axioms, and it is consistent if some finitely branching interpretation satisfies all of them.

$\mathcal{ALCSCC}^{++}$ is [the description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md): it replaces successor restrictions by $\mathrm{sat}(\mathit{con})$, interpreted with $\sigma(\mathcal U) = \Delta^{\mathcal I}$, $\sigma(r) = r^{\mathcal I}(d)$ and $\sigma(C) = C^{\mathcal I}$ over finite interpretations. Consistency of $\mathcal{ALCSCC}^{++}$ TBoxes is NEXPTIME-complete (not read; unverified).

*Concrete domains.* A concrete domain $\mathcal D = (D, P_1^{\mathcal D}, \ldots)$ is a set $D$ with a relation $P^{\mathcal D} \subseteq D^k$ for each predicate $P$ of arity $k$. Feature names $f$ are interpreted as partial functions from $\Delta^{\mathcal I}$ into $D$. A *feature role* $P(\alpha_1, \ldots, \alpha_k)$, with pointers $\alpha_i$ of the form $f$ or $\mathit{next}\,f$, relates $d$ to $e$ if and only if the values of the features at $d$ (for $f$) and at $e$ (for $\mathit{next}\,f$) are defined and satisfy $P$. In $\mathcal{ALCSCC}^{++}(\mathcal D)$ feature roles may occur as set variables in sat-restrictions. A concrete domain is *JD* if equality on $D$ is definable by a quantifier-free, equality-free first-order formula over its signature.

## Sources

- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics", in *Automated Deduction – CADE 30*, Lecture Notes in Computer Science 15943, Springer, 2025, pp. 676–695, <https://doi.org/10.1007/978-3-031-99984-0_35>; numbers from the extended version arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>: Section 2 (concrete domains, JD, QFBAPA), Section 3 (ALCO, ALCOSCC, feature roles, TBoxes, consistency) and Section 6 (sat-restrictions, ALCSCC++(D), transitivity axioms).
