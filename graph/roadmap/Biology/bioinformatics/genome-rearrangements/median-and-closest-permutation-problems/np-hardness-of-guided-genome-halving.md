# NP-hardness of guided genome halving

The decision version of guided genome halving with one outgroup, under the breakpoint distance and with a score bound, is NP-hard.

A [genome](genome.md) is a list of linear chromosomes, each a list of signed symbols, a symbol together with an orientation. A [doubled genome](doubled-genome.md) is a genome whose symbols also carry a Boolean copy label. A genome is [well formed](well-formed-2.md) on $1, \dots, n$ with $\chi$ chromosomes when it has $\chi$ nonempty chromosomes and each symbol $1, \dots, n$ occurs exactly once, in one of its two orientations. A doubled genome is [well formed](well-formed-doubled.md) on $1, \dots, n$ with $2\chi$ chromosomes when it has $2\chi$ nonempty chromosomes and each labelled copy $(i, \mathrm{false})$ and $(i, \mathrm{true})$ of each $i \in \{1, \dots, n\}$ occurs exactly once, in one of its two orientations, with no other symbol. The [breakpoint distance](breakpoint-distance.md) $d_B(g, h)$ is the number of adjacencies of $g$ absent from $h$, where the adjacencies of a chromosome are its internal links, unordered pairs of neighbouring extremities, together with its two telomeres.

For a genome $a$ and a labelling $\ell$ of its symbols by copy labels, the [doubled ancestor](doubled-ancestor.md) is the doubled genome $A' \oplus A''$, where $A'$ is $a$ with each symbol $i$ [labelled](label-copies.md) $\ell(i)$ and $A''$ is $a$ with each symbol labelled $\lnot\ell(i)$. For a doubled genome $t$ and an outgroup genome $r$, the [guided score](guided-score.md) of $(a, \ell)$ is

$$
d_B(A' \oplus A'', t) + d_B(a, r).
$$

An [instance](instance-data.md) is a doubled genome $t$, a genome $r$ and a bound $k$. The [decision problem of guided genome halving](guided-genome-halving-dec.md) [decodes](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode.md) its bit-string input as an instance. It answers yes exactly when the bit string decodes to some $(t, r, k)$ such that, with $n$ the number of symbol occurrences in $r$ and $\chi$ the number of its chromosomes:

- $r$ is well formed on $1, \dots, n$ with $\chi$ chromosomes;
- $t$ is a well-formed doubled genome on $1, \dots, n$ with $2\chi$ chromosomes;
- some genome $a$, well formed on $1, \dots, n$ with $\chi$ chromosomes, and some labelling $\ell$ have guided score at most $k$.

Undecodable bit strings and malformed instances are no-instances.

**Theorem.** The decision problem of guided genome halving is [NP-hard](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md): every problem in NP reduces to it by a polynomial-time many-one reduction.

## Remarks

The source's claims beyond the statement above.

Section 5 of Zheng et al. relates this problem to breakpoint median; its Theorem 1 gives the optimality implication.

**Optimization version.** Given a doubled genome $T$ and an ordinary outgroup genome $R$, find a doubled ancestor $A' \oplus A''$ minimizing $d_B(A' \oplus A'', T) + d_B(A, R)$, where $A$ denotes $A'$ with copy labels erased. For two genomes $G, H$ on the same genes $\{1, \dots, n\}$ with the same number $\chi$ of chromosomes, $d_B(G, H) = n + \chi - \#\{\text{shared adjacencies}\}$.

**The implication.** For genomes $P, Q, R$ on the same genes with the same number of chromosomes, set $T = P^1 \oplus Q^2$ (copy label $1$ on every gene of $P$, label $2$ on every gene of $Q$; these stand for the two Boolean labels above). Then the halved genome $A$ of any optimal solution for $(T, R)$ minimizes $d_B(A,P) + d_B(A,Q) + d_B(A,R)$, i.e. it solves the breakpoint median problem for $P, Q, R$, which is NP-hard.

Every internal link of $T = P^1 \oplus Q^2$ joins genes of the same copy label. Each telomere of $A$ occurs with both labels in either doubled ancestor. Hence replacing an optimal $A' \oplus A''$ by $A^1 \oplus A^2$ (all labels $1$ in the first half, all $2$ in the second) keeps every adjacency shared with $T$ and does not change the outgroup term, so an optimal solution of this labelled form exists (Lemma 1). For such solutions the shared adjacencies split into those of $A^1$ with $P^1$ and those of $A^2$ with $Q^2$, giving $d_B(A^1 \oplus A^2, T) = d_B(A, P) + d_B(A, Q)$ (Lemma 2). The objective therefore equals the breakpoint median objective. A genome $A^*$ with a smaller median score would give a solution with a smaller objective, a contradiction.

In contrast, genomic distance and unguided genome halving are computable in linear time. The hardness motivates heuristics: guided halving algorithms steer the arbitrary choices of the linear-time halving algorithm toward the outgroups and then improve the result by local search along trajectories to median solutions. They were applied to reconstruct the pre-doubling ancestor of baker's yeast and *Candida glabrata*.

## Sources

- C. Zheng, Q. Zhu, Z. Adam, D. Sankoff, "Guided genome halving: hardness, heuristics and the history of the Hemiascomycetes", *Bioinformatics* 24 (2008), i96–i104, Section 2 (genomes, breakpoint distance, genome halving, problem statement) and Section 5 (reduction from the breakpoint median problem, Lemmas 1–2 and Theorem 1), <https://doi.org/10.1093/bioinformatics/btn146> (PMC2718624).
