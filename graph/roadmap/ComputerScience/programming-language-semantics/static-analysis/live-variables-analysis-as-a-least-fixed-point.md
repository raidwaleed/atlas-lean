# Live-variables analysis as a least fixed point

Let a control-flow graph be given, with a set $\mathrm{Vars}$ of variables. Each node is an assignment $X = E$, a branch condition $E$ (of an `if` or a `while`), an `output` $E$, a declaration `var` $X_1, \dots, X_n$, an exit node, or a node of another kind. Write $\mathrm{vars}(E) \subseteq \mathrm{Vars}$ for the set of variables that occur in $E$.

Assign to each node $v$ a set $[\![v]\!] \subseteq \mathrm{Vars}$, and let

$$\mathrm{JOIN}(v) = \bigcup_{w \in \mathrm{succ}(v)} [\![w]\!],$$

which is empty when $v$ has no successor. The constraints of the analysis are

- $[\![v]\!] = (\mathrm{JOIN}(v) \setminus \{X\}) \cup \mathrm{vars}(E)$ for an assignment $X = E$;
- $[\![v]\!] = \mathrm{JOIN}(v) \cup \mathrm{vars}(E)$ for a branch condition $E$ and for `output` $E$;
- $[\![v]\!] = \mathrm{JOIN}(v) \setminus \{X_1, \dots, X_n\}$ for a declaration `var` $X_1, \dots, X_n$;
- $[\![v]\!] = \emptyset$ for an exit node;
- $[\![v]\!] = \mathrm{JOIN}(v)$ for every other node.

Order the families $([\![v]\!])_v$ by inclusion at every node. The right-hand sides together define a map from families to families, and this map is monotone. The result of *live-variables analysis* is its [least fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md). The set that it assigns to a node $v$ is the set of variables live before $v$ according to the analysis.

## Remarks

See [Live-variables analysis](live-variables-analysis.md) for the property that the analysis approximates and for the time of the naive fixed-point algorithm, and [The result of live-variables analysis is the least solution of its constraints](is-least-live-variables.md) for the property that characterizes the result.

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, 2022, <https://cs.au.dk/~amoeller/spa/>, Section 5.4

## Related topics

- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)
