# Gate and ancilla counts for a clean comparator with a constant

Use the gate set NOT, CNOT and Toffoli, and call an ancilla clean if it starts and ends in $0$. For every width $w\ge1$ and every integer $c$ with $1\le c<2^w$ there is a circuit with at most $16w-9$ gates and $5w-3$ clean ancillas mapping

$$\lvert r \rangle \lvert t \rangle \longmapsto \lvert r \rangle \lvert t \oplus [r < c] \rangle$$

for every $w$-bit number $r$ and every bit $t$. Here $[r<c]$ is $1$ if $r<c$ and $0$ otherwise.

## Depends on

- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md), for the gates NOT ($X$), CNOT and Toffoli

## Proof depends on

- [Reversible simulation with explicit gate and ancilla counts](reversible-simulation-with-explicit-gate-and-ancilla-counts.md), with the bits of $c$ as constants
- [A comparator with one output](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/binary-greater-than.md), for the gates of the comparator
- [The comparator decides strict numerical order](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/binary-greater-than-computes.md)
- [Gate count for strict comparison](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/size-binary-greater-than.md)

## Sources

- The result is derived here from the pages listed above.
