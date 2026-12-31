# Reversible simulation with explicit gate and ancilla counts

Let $f:\{0,1\}^n\to\{0,1\}^m$ be computed by a Boolean circuit with $s$ gates, where each gate computes some Boolean function of at most two arguments. An argument of a gate is an input bit, the value of an earlier gate or a constant, and each of the $m$ outputs is an input bit, the value of a gate or a constant.

Use the gate set NOT, CNOT and Toffoli, and call an ancilla clean if it starts and ends in $0$. There is a circuit over this gate set with $s$ clean ancillas and at most $8s+m$ gates that maps

$$\lvert x \rangle \lvert y \rangle \longmapsto \lvert x \rangle \lvert y \oplus f(x) \rangle$$

for every $x\in\{0,1\}^n$ and every $y\in\{0,1\}^m$. If every gate of the Boolean circuit is an AND, OR or NOT gate, at most $6s+m$ gates suffice.

## Depends on

- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md), for the gates NOT ($X$), CNOT and Toffoli

## Proof depends on

- [Algebraic normal form and degree of Boolean functions](../../cryptography/hash-functions/algebraic-cryptanalysis-and-zk-hashes/algebraic-normal-form-and-degree-of-boolean-functions.md), for functions of at most two variables

## Sources

- The two counts are derived here. The method, which computes every gate value into an ancilla, copies the outputs and uncomputes, is the one on the page [Reversible simulation of classical circuits](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/reversible-simulation-of-classical-circuits.md).
