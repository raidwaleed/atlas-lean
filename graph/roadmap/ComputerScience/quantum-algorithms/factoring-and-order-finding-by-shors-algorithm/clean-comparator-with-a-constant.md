# Clean reversible comparator with a constant

Use the gate set NOT, CNOT and Toffoli, and call an ancilla clean if it starts and ends in $0$. There is a constant $K$ such that for every width $w \ge 1$ and every
integer $c$ with $0 \le c \le 2^w$ there is a circuit with at most $Kw$ gates and at most $Kw$ clean ancillas mapping

$$\lvert r \rangle \lvert t \rangle \longmapsto \lvert r \rangle \lvert t \oplus [r < c] \rangle$$

for every $w$-bit number $r$ and every bit $t$. For $c = 0$ it acts as the identity and for $c = 2^w$ as an unconditional NOT on the target.

## Depends on

- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md), for the gates NOT ($X$), CNOT and Toffoli

## Proof depends on

- [Gate and ancilla counts for a clean comparator with a constant](clean-comparator-gate-and-ancilla-counts.md), for $1 \le c < 2^w$

## Sources

- The result is derived here from the pages listed above.
