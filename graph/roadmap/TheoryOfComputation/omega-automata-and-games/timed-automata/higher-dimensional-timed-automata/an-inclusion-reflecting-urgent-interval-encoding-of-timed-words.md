# An inclusion-reflecting urgent interval encoding of timed words

Let $A$ be a nondeterministic timed automaton over a finite alphabet $\Sigma$, with
finitely many transitions, clocks initially zero, no location restrictions and no silent
transitions. Guards are Boolean combinations of comparisons of a single clock with a
nonnegative integer. Each transition reads one letter, testing its guard before resetting
its designated clocks. Acceptance is by final location.

Choose a fresh label $\#$ outside $\Sigma$. For a finite word
$w=(d_1,a_1)\cdots(d_n,a_n)$ with $d_i > 0$ and $a_i\in\Sigma$, put $t_0=0$ and
$t_i=d_1+\cdots+d_i$. Define $J(w)$ to be the timed interval pomset of duration $t_n$
with empty initial and final interfaces and the following events in sequence:

- one event labeled $a_i$ with interval $[t_i,t_i]$ for each $i=1,\ldots,n$;
- one last event labeled $\#$ with interval $[t_n,t_n]$.

For $n=0$ there is just the end event at time zero. Otherwise the end event follows the
last ordinary event in the sequence even though their timestamps coincide. No delay after
the last letter is part of the word.

The map $J$ is injective. One can effectively construct a higher-dimensional timed
automaton $H(A)$ of dimension at most one, using two additional clocks, whose language is
exactly

$$
\mathcal L(H(A))=\{J(w):w\in L(A)\}.
$$

Here $L(A)$ is the accepted language of finite positive-delay words and $\mathcal L$ records
the timed interval pomsets of accepting paths. Events of $H(A)$ take zero time; every
accepting path contains the end event. For any two such inputs over the same alphabet,
using the same end label,

$$
L(A_1)\subseteq L(A_2)\quad\Longleftrightarrow\quad
\mathcal L(H(A_1))\subseteq\mathcal L(H(A_2)).
$$

Thus no algorithm decides language inclusion given two higher-dimensional timed automata.
This holds already in dimension at most one and therefore also without a dimension bound.

## Depends on

- [Higher-dimensional timed automata and their languages](higher-dimensional-timed-automata-and-their-lang.md)
- [Timed automata over finite timed words](../decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bad computation histories over positive-delay finite timed words](bad-computation-histories-over-positive-delay-finite-timed-words.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. In the delay-word convention, the source
uses an injective translation compatible with concatenation. It also extends region
equivalence to HDTAs to study their languages after forgetting times. No concatenation
property is asserted here for the encoding $J$ with its final marker.

## Sources

The terminated encoding and the inclusion argument for positive delays are derived here.
For the HDTA conventions, the separate delay-word translation and the region comparison:

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier,
  *Higher-dimensional timed automata for real-time concurrency*, in *Design and Verification
  of Cyber-Physical Systems: From Theory to Applications*, Lecture Notes in Computer Science
  16060, pp. 66–100, Springer, 2026, doi:10.1007/978-3-032-16855-9_4, sections on the
  translation from timed automata to HDTAs, its language and inclusion results, and region
  equivalence (not read; unverified).
