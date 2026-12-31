# Plane tilings and empty-memory satisfiability with a single relation

Encode a finite set $T$ of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
by a list of quadruples $(t_N,t_E,t_S,t_W)$ of natural numbers, ignoring duplicates.
These are the north, east, south and west colors of a tile $t$. A valid tiling assigns
a tile to every point of $\mathbb Z^2$, without rotation or reflection, so that all
facing edges match. East adds $(1,0)$ and north adds $(0,1)$.

In [monomodal memory logic](monomodal-memory-logic.md), number the propositional letters
by the natural numbers and encode formulas as finite syntax trees. Use the
[hub formula $G$, cell test $C$ and direction boxes](four-commuting-grid-moves-enforced-by-one-remembered-hub.md).
Reserve letters $0$ through $5$ for $H,P,E,W,N,S$ in that order. Number the distinct
tiles from zero in order of first occurrence and use letter $6+i$ as $p_t$ for tile
number $i$. Expand finite connectives in this order, using lexicographic order for
pairs and associating to the right. Let $A_T$ assert that exactly one tile letter
holds, and set

$$
\begin{aligned}
A_T &= \left(\bigvee_{t\in T}p_t\right)\wedge
       \bigwedge_{s,t\in T,\;s\ne t}\neg(p_s\wedge p_t),\\
L_T &= A_T\wedge\bigwedge_{t\in T}\left(p_t\to
       \left([E]\bigvee_{s\in T,\;s_W=t_E}p_s
       \wedge [N]\bigvee_{s\in T,\;s_S=t_N}p_s\right)\right),\\
\varphi_T &= G\wedge\Box(C\to L_T).
\end{aligned}
$$

An empty disjunction is false and an empty conjunction is true. In particular, an
empty tile set gives an unsatisfiable formula.

The map from lists to $\varphi_T$ is a computable many-one reduction: $T$ tiles the
plane if and only if $\varphi_T$ holds at some world of some nonempty Kripke model
with one accessibility relation and initially empty memory. There is no finiteness
restriction on the model. Consequently, no algorithm decides satisfiability of
arbitrary formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$ under these conventions.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Four commuting grid moves enforced by one remembered hub](four-commuting-grid-moves-enforced-by-one-remembered-hub.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Many-one reducibility of predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducibility/a-computable-transformation-of-inputs.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [North and east matches suffice](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/is-valid-iff.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

The reduction and its correctness are derived here. The references below give the
context for the undecidability statement and the grid conventions of
$\mathcal{ALC}_{\mathrm{self}}$. The single relation corresponds to the role $R$,
and remember and known correspond to $\mathsf I$ and $\mathsf{me}$, respectively.

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §3, Theorem 1 and its proof, p. 5 (not read; unverified).
- M. Marx, “Narcissists, Stepmothers and Spies,” *Proceedings of the 2002 International Workshop on Description Logics*, CEUR Workshop Proceedings 53, 2002 ([proceedings PDF](https://ceur-ws.org/Vol-53/narcists.pdf)): §3, Theorem 2, formulas (5)–(13) and Fig. 1, PDF pp. 5–7 (not read; unverified).
