# The quantum MacWilliams identity

Let $\mathcal{E}_d$ be the set of $n$-qubit Pauli products $\sigma_1 \otimes \cdots \otimes \sigma_n$,
$\sigma_j \in \{I, X, Y, Z\}$, with exactly $d$ non-identity factors. Let $O_1, O_2$ be operators on $n$ qubits (complex
$2^n \times 2^n$ matrices) with $\operatorname{Tr} O_1 \ne 0$, $\operatorname{Tr} O_2 \ne 0$ and
$\operatorname{Tr}(O_1 O_2) \ne 0$, put

$$A_d = \frac{1}{\operatorname{Tr} O_1 \operatorname{Tr} O_2} \sum_{E \in \mathcal{E}_d} \operatorname{Tr}(E O_1) \operatorname{Tr}(E^{*} O_2), \qquad
B_d = \frac{1}{\operatorname{Tr}(O_1 O_2)} \sum_{E \in \mathcal{E}_d} \operatorname{Tr}(E O_1 E^{*} O_2),$$

and let $A(x, y) = \sum_{d=0}^n A_d x^{n-d} y^d$ and $B(x, y) = \sum_{d=0}^n B_d x^{n-d} y^d$ be the homogeneous
[Shor–Laflamme $A$](shor-laflamme-a.md) and [Shor–Laflamme $B$](shor-laflamme-b.md) enumerators. Then for all
$x, y \in \mathbb{C}$

$$2^n \operatorname{Tr}(O_1 O_2)\, B(x, y) = \operatorname{Tr} O_1 \operatorname{Tr} O_2\, A(x + 3y, x - y).$$

## Remarks

The source's claims beyond the statement above. The homogeneous identity gives the usual one-variable substitution when $1 + 3z \ne 0$ (Shor and Laflamme, equation (6)).

With $A(z) = A(1, z) = \sum_{d=0}^n A_d z^d$ and $B(z) = B(1, z) = \sum_{d=0}^n B_d z^d$ the identity then reads (p. 1)

$$B(z) = \frac{\operatorname{Tr} O_1 \operatorname{Tr} O_2}{2^n \operatorname{Tr}(O_1 O_2)}\, (1 + 3z)^n\, A\Big( \frac{1 - z}{1 + 3z} \Big).$$

Shor and Laflamme note that this is the form of the [MacWilliams identities](../../../InformationTheory/error-correcting-codes/macwilliams-identity.md) for codes over $\mathrm{GF}(4)$ (p. 2).

If $O_1 = O_2$ is the projector onto a nonzero code, then $0 \le A_d \le B_d$ for every $d$ by the Cauchy–Schwarz inequality (p. 2). Shor and Laflamme use this with linear programming to rule out codes (p. 1). No degenerate five-qubit code encodes one qubit and corrects an arbitrary error on one qubit, so the [perfect five-qubit code](../small-stabilizer-codes/five-qubit-code-is-perfect.md) is the best possible in this respect. No nine-qubit code encodes one qubit and corrects an arbitrary error on two qubits.

## Related topics

- [MacWilliams identity](../../../InformationTheory/error-correcting-codes/macwilliams-identity.md): the classical identity

## Sources

- P. Shor and R. Laflamme, *Quantum analog of the MacWilliams identities for classical coding theory*, Phys. Rev. Lett. 78 (1997), 1600–1602, read in arXiv:quant-ph/9610040v1, <https://arxiv.org/abs/quant-ph/9610040v1>: equations (1) and (3)–(6) (the sets $\mathcal{E}_d$, the weights $A_d$, $B_d$, the weight enumerator and the identity), equations (7)–(9) and (14) (the proof), and pp. 2–3 (the projector case and the codes ruled out).
