# Extending a plane partition by stars preserves its saving

Let $P$ be a set of $n$ plane points with no three collinear and let $S\subseteq P$ have $b$ points. If the complete geometric graph on $S$ admits a partition into at most $b-p$ plane subgraphs for an integer $p$ with $1 \leq p \leq b$, the complete geometric graph on $P$ admits a partition into at most $n-p$ plane subgraphs. The parts on $S$ can be retained unchanged, and every added part is a plane star.

## Proof sketch

The proof uses:

- The source's proof of Lemma 6 (p. 9:3): take the $n-b$ stars centred at the points of $P\setminus S$ together with the at most $b-p$ plane parts on $S$, and delete duplicate edges, keeping each edge with both endpoints outside $S$ in just one star. No edge on $S$ lies in an added star, every star is plane, and there are at most $(n-b)+(b-p)=n-p$ parts.

## Remarks

The statement uses:

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for plane parts and their edge partition.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:3, Lemma 6.
