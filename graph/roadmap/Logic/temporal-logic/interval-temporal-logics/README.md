# Interval temporal logics

The Halpern–Shoham logic of Allen's interval relations and its Horn fragments, with the decidability of their satisfiability problems.

- [Horn fragments of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md)
- [Satisfies At](satisfies-at.md)
- [Satisfies At](satisfies-at-2.md)
- [Turing machines with a left-end marker and their computation from the empty tape](turing-machines-with-a-left-end-marker.md)
- [The triples-to-cells function of a Turing machine](triples-to-cells-function.md)
- [The cases of the triples-to-cells function exclude each other on the triples of a computation](triples-to-cells-cases-exclude-each-other.md)
- [The triples-to-cells function determines the computation](triples-to-cells-function-determines-the-computation.md)
- [The up-neighbour properties determine the enumeration of the octant grid](up-neighbours-determine-the-octant-enumeration.md)
- [When the barred interval relation is the converse of an interval relation](converses-of-the-interval-relations.md)
- [Removing boxes and conjunctions under modal operators from Horn formulas with fresh variables](removing-boxes-from-horn-formulas-with-fresh-variables.md)
- [Halting of Turing machines with a left-end marker from the empty tape is undecidable](halting-from-the-empty-tape-is-undecidable.md)
- [Non-halting reduces to diamond Horn satisfiability over orders with an ascending chain unbounded above](non-halting-reduces-to-diamond-horn-satisfiability.md)
- [Order reversal mirrors the Horn formulas of the Halpern–Shoham logic](order-reversal-mirrors-horn-formulas.md)
- [Non-halting reduces to diamond Horn satisfiability over orders with a descending chain unbounded below](non-halting-reduces-to-satisfiability-over-descending-chains.md)
- [Non-halting reduces to diamond Horn satisfiability under the irreflexive semantics over orders with an infinite ascending chain](non-halting-reduces-to-irreflexive-diamond-horn-satisfiability.md)
- [Halting reduces to diamond Horn satisfiability over finite orders](halting-reduces-to-finite-diamond-horn-satisfiability.md)
- [Satisfiability of diamond Horn interval logic is undecidable](diamond-horn-hs-satisfiability-is-undecidable.md)
- [Difference HS over traces with constraints for A, L or O is Σ¹₁-hard](difference-hs-over-traces-sigma-1-1-hard.md)
- [Computation-encoding language and interesting infixes for a two-counter automaton](subinterval-two-counter-language.md)
- [The two-counter computation language is regular](subinterval-two-counter-language-regular.md)
- [Two-counter acceptance via equal-length interesting infixes](subinterval-two-counter-acceptance-infixes.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)
- [Endpoint-marking formulas in the logic of subintervals](subinterval-endpoint-marking-formulas.md)
- [Encoding a finite-state automaton in the logic of subintervals](subinterval-encoding-finite-automaton.md)
- [Cloud in a subinterval model](subinterval-cloud.md)
- [The cloud formula forces a cloud over finite linear orders](subinterval-cloud-formula.md)
- [Endpoint-marking characterization of interesting infixes](subinterval-interesting-infix-endpoints.md)
- [Satisfiability of the logic of subintervals over strongly discrete orders is undecidable](subinterval-undecidable-strongly-discrete.md)
- [Forcing infinite discrete models and orienting the initial natural-number fragment](subinterval-orientation-infinite-discrete.md)
- [Infinite computation-encoding language and nice words for a two-counter automaton](subinterval-infinite-two-counter-language.md)
- [Safety automaton for the infinite two-counter computation language](subinterval-infinite-language-safety-regular.md)
- [Two-counter non-halting via nice infinite words](subinterval-two-counter-nonhalting-nice-words.md)
- [Encoding a safety automaton on infinite words in the logic of subintervals](subinterval-encoding-safety-automaton.md)
- [The curve in a discrete subinterval model](subinterval-curve.md)
- [The curve characterizes nice infinite words with infinitely many X-symbols](subinterval-curve-nice-words.md)
- [Satisfiability of the logic of subintervals over discrete orders with an infinite interval is undecidable](subinterval-undecidable-infinite-discrete.md)
- [Satisfiability of the logic of subintervals over classes of discrete orders with arbitrarily long chains is undecidable](subinterval-undecidable-discrete-classes.md)
- [Synthesis problem for interval temporal logic with an equivalence over points](synthesis-problem-for-interval-temporal-logic.md)
- [Synthesis for fragments of interval temporal logic is undecidable](synthesis-for-fragments-of-interval-temporal.md)
- [Relation](relation.md)
- [Comparison](comparison.md)
- [Semantics](semantics.md)
- [Rel](rel.md)
- [Holds](holds.md)
- [Not holds strict self](not-holds-strict-self.md)
- [Holds weak punctual self](holds-weak-punctual-self.md)
- [Holds weak of strict](holds-weak-of-strict.md)
- [Valuation](valuation.md)
- [Literal](literal.md)
- [Satisfies At mono](satisfies-at-mono.md)
- [Clause satisfies At iff](clause-satisfies-at-iff.md)
- [Fragment](fragment.md)
- [In Fragment](in-fragment.md)
- [In Fragment](in-fragment-2.md)
- [Is Core](is-core.md)
- [Is Discrete](is-discrete.md)
- [Satisfiable](satisfiable.md)
- [Is Proper Subinterval](is-proper-subinterval.md)
- [Is Proper Subinterval iff](is-proper-subinterval-iff.md)
- [Formula](formula-2.md)
- [Model](model.md)
- [Satisfies](satisfies.md)
- [Satisfies atom](satisfies-atom.md)
- [Satisfies neg](satisfies-neg.md)
- [Satisfies and](satisfies-and.md)
- [Satisfies during](satisfies-during.md)
- [To Kripke](to-kripke.md)
- [To Modal](to-modal.md)
- [Satisfies iff to Kripke](satisfies-iff-to-kripke.md)
- [Satisfiable In](satisfiable-in.md)
- [Is Discrete](is-discrete-2.md)
- [Halpern–Shoham interval temporal logic is undecidable](halpern-shoham-interval-undecidable.md)

## The logic of subintervals

The logic of subintervals is the fragment of Halpern and Shoham's modal logic of time intervals whose only modality is $\langle D\rangle$, "during": $\langle D\rangle\varphi$ holds on an interval if $\varphi$ holds on some [proper subinterval](is-proper-subinterval.md). The pages on it use the following notation.

Let $(D, \le)$ be a linear order. An *interval* over $D$ is a pair $[a, b]$ with $a, b \in D$ and $a \le b$; $I(D)$ is the set of all intervals. For a finite set $\mathrm{Var}$ of propositional variables, a *labeling* is a function $\gamma : I(D) \to \mathcal P(\mathrm{Var})$, and $M = (I(D), \gamma)$ is a [model](model.md). The [formulas](formula-2.md) are

$$
\varphi ::= v \mid \neg\varphi \mid \varphi \wedge \varphi \mid \langle D\rangle\varphi \qquad (v \in \mathrm{Var}),
$$

with $M, [a, b] \models v$ iff $v \in \gamma([a, b])$, Boolean connectives as usual, and $M, [a, b] \models \langle D\rangle\varphi$ iff $M, [a', b'] \models \varphi$ for some interval $[a', b'] \neq [a, b]$ with $a \le a'$ and $b' \le b$ ([satisfaction](satisfies.md)). A formula is [satisfiable in a class](satisfiable-in.md) $\mathcal D$ of orders if $M, [a, b] \models \varphi$ for some $(D, \le) \in \mathcal D$, some labeling $\gamma$ of $I(D)$ and some initial interval $[a, b]$. An order is [discrete](is-discrete-2.md) if every point with a successor (predecessor) has an immediate one: for all $a < b$ there are $a', b'$ with $a < a'$, $b' < b$ and nothing strictly between $a$ and $a'$ or between $b'$ and $b$.

Halpern–Shoham logic has one modality for each of Allen's relations between intervals (after, begins, ends, during, overlaps, later, and their inverses); the logic of subintervals keeps only $\langle D\rangle$, with $[D]\varphi = \neg\langle D\rangle\neg\varphi$. Over dense orders its satisfiability problem is decidable, as is satisfiability of the reflexive variant (where $[a', b'] = [a, b]$ is allowed) over discrete orders.

Since $\langle D\rangle$ looks only inside the current interval, the truth of a formula on $[a, b]$ depends only on the labeling of the subintervals of $[a, b]$; over finite orders the intervals form a directed acyclic graph in which $[a, b]$ with $a < b$ has the two immediate subintervals $[a + 1, b]$ and $[a, b - 1]$, leveled by length. Intervals $[a, a]$ of length $0$ have no proper subintervals.

## Sources

- J. Marcinkowski and J. Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21>; also arXiv:1010.4529v1 ("The Last Paper on the Halpern–Shoham Interval Temporal Logic"), <https://arxiv.org/abs/1010.4529v1>: Section 2 (Preliminaries: intervals, labelings, the semantics of $\langle D\rangle$, satisfiability in a class of orders, discreteness) and the introduction.
- J. Y. Halpern and Y. Shoham, "A propositional modal logic of time intervals", *Journal of the ACM* 38(4):935–962, 1991, <https://doi.org/10.1145/115234.115351>: Halpern–Shoham logic, as recalled in the introduction of the first source.
