# A total reduction through halting of explicit-transfer Minsky programs

Fix a deterministic two-register Minsky program $P$ and a starting configuration $a$. Let $H\subseteq\mathbb N$ be the codes of triples $b=(s,m,n)$ reachable from $a$ in $P$ by a finite run, possibly empty. Let $S\subseteq\mathbb N$ be the codes of a finite relational vocabulary, a finite list of unary conjunctive views with inequalities, and a sentence over those views using only unary view atoms, $\neg,\wedge,\exists$, true in some finite structure for the vocabulary. Each predicate rejects malformed codes of its own input type.

There is a total many-one reduction $F$ from $H$ to $S$ with a legal output on every input. For a target triple it first builds a program starting with both registers zero, with a single designated halt label $h$, and outputs the nine counter-machine conditions for that program, additionally requiring a unique zero element. Every other label has one instruction. An increment has an explicit next label. A test has a positive target reached after decrement and a zero target reached without changing either register. The other register never changes in a step on the tested register. There is no instruction at $h$. For the local test on a configured successor only, a halted configuration is repeated unchanged; it need not have a successor.

Use strings encoded by a leading one followed by fixed-width character codes, with distinct characters for digits, punctuation and instruction tags. Use delimited triples of canonical binary numerals. For the intermediate program list the entry label, $h$ and the instructions in source order as $(i,+,j,t)$ or $(i,?,j,t,t_0)$, with register $j\in\{1,2\}$ and explicit targets. Use delimited declaration and view lists and a fully parenthesized sentence, with names indexed in binary. Invalid input goes to one unary relation $R$, the view $V(x)\leftarrow R(x)$ and the contradiction $\exists x\,(V(x)\wedge\neg V(x))$.

## Depends on

- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md): vocabulary and conditions 1–9, with the explicit transfers and halt convention specified here.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md)

## Proof sketch

**Testing the target.** Include all source, target, initial and queried labels. Use fresh control labels throughout the construction. A finite prefix of increments loads the two components of $a$, then enters its label, directly if the prefix is empty. Route every entry to $s$, including the initial entry, through an equality test for $m$ and then one for $n$. To compare a register with $k$, test and decrement up to $k$ times, recording the number removed in the control. Early zero means failure. After $k$ removals test once more: zero means success, positive means failure with $k+1$ removed. On each exit restore the recorded number by that many increments, using the exit target directly for zero restorations. This includes $k=0$. A failed comparison goes to the original instruction at $s$, bypassing the test this once; two successes go to $h$. A missing original instruction goes to a fresh increment loop, never to $h$. Thus the visits to the simulated labels reproduce the original run until the first exact hit, including a hit before a missing instruction. The new program reaches $h$ exactly on a hit.

**Unary tests.** Write $D$ for successor, $Z$ for zero, $J$ for last, $C$ for configuration and $L_i$ for a label predicate. A pattern below defines a unary view by projecting onto its indicated time or other distinguished variable, existentially binding all remaining variables. Use identity views for the unary relations. Forbid a pattern by excluding a witness to its view. An inclusion of unary tests $X\subseteq Y$ excludes $\exists x\,(X(x)\wedge\neg Y(x))$; disjunction uses De Morgan's law.

- For conditions 1–3 exclude $D(x,x)$ and pairs of edges with the same source and unequal ends or the same end and unequal sources. Project $D$ to its two columns to get outgoing and incoming tests. Exclude incoming at zero and outgoing at last. Require outgoing to imply zero or incoming, and incoming to imply outgoing or last.
- For 8 and 9 require every $L_i$ nonempty and forbid $L_i(x),L_i(y),x\ne y$ and $L_i(x),L_j(x)$ for $i\ne j$. For each of the three non-time fields forbid two $C$ tuples agreeing on time but differing in that field. Require each configured time to have a tuple with one of the listed labels. Test label $i$ by $C(x,l,u,v),L_i(l)$ projected to $x$.
- For 4, 6 and 7 require $Z$ nonempty and singleton by the same tests. Require every zero $x$ to satisfy $C(x,l,x,x),L_{\rm entry}(l)$. Require some time with label $h$. Every configured time without label $h$ must have a configured successor, tested by $D(x,y),C(y,l,u,v)$.
- For 5 let $B(x)$ project the pattern $C(x,l,u_1,u_2),D(x,y),C(y,l',v_1,v_2)$. For each current label $i$ use $B(x)$ and the label test as a guard. An update view adds $L_t(l')$ for its chosen destination and identifies the unchanged register variables. On an increment add $D(u_j,v_j)$. On a positive test add $D(v_j,u_j)$. On a zero branch identify both pairs of register variables and use destination $t_0$. For $h$ likewise copy both values and use destination $h$. To select the two test branches, use the unary projection of $C(x,l,u_1,u_2),Z(u_j)$ or its negation **outside** the view. Require each guarded case to imply its update view. Uniqueness of the time successor and of each configuration makes these projections refer to the same tuples.

All view inequalities compare variables already bound by relational atoms. All outer tests use only unary view atoms. Parsing, expanding the bounded comparisons and restoration chains, numbering fresh labels and views, and looping over instructions and pairs of labels use finite scans, copies and binary counters on stacks. No bound on the running time of $P$ is used.

**Finite models.** Follow configured times from the unique zero. Until $h$, a next time exists. A repetition would pull back by injectivity to a predecessor of zero, so finiteness forces a visit to $h$. By induction each register of value $k$ is represented by the time at depth $k$ on this chain: increment advances by functionality, positive decrement goes back by injectivity, and only depth zero is marked zero. Thus this is an actual run, not merely a collection of configurations including an unrelated halt.

Conversely, for a run first reaching $h$ in $N$ steps use the chain $0,\ldots,N$ with its endpoints marked, plus isolated, distinct label representatives. Store the actual configuration at each time, representing each register by its depth on the chain. A register at time $i$ is at most $i$ because it starts at zero and increases by at most one per step. All tests therefore hold, including for $N=0$. The contradiction handles all malformed inputs.

## Expansion

Compare the local conditions with the cited finite-model construction. Check the transfers at a successful zero branch and at a positive decrement separately, and test a target already reached at the initial configuration.

## Sources

The full-target comparison, explicit transfers and reduction are derived here. For the local view construction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
