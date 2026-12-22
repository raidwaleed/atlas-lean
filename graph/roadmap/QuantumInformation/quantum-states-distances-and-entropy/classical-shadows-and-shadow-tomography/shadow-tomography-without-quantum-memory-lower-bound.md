# Chen-Cotler-Huang-Li: shadow tomography without quantum memory needs many samples

For every $M \ge 2$ there is a family of $M$ observables $O_1, \dots, O_M$ on $n$ qubits such that every protocol that measures the copies of an unknown state $\rho$ one at a time (with arbitrary adaptivity but without quantum memory across copies) and predicts all $M$ expectation values $\mathrm{tr}(O_x \rho)$, $x = 1, \dots, M$, to error $0 < \varepsilon < 0.29$ with probability at least $2/3$ requires

$$
T = \Omega\Bigl( \frac{\min\{M/\log M,\ 2^n\}}{\varepsilon^2} \Bigr)
$$

copies. For even $M$ the family can be taken random: $O_i = U_i Z_n U_i^\dagger$ and $O_{i + M/2} = -O_i$ for $i \le M/2$, with $U_i$ independent Haar-random unitaries on $n$ qubits and $Z_n$ the Pauli-$Z$ operator on the last qubit, and the bound then holds with constant probability over the family. For odd $M \ge 3$ take a family for $M - 1$ and append any one observable: a protocol that predicts all $M$ values also predicts the first $M - 1$, and $(M-1)/\log(M-1)$ has the same order as $M/\log M$. In contrast, protocols with quantum memory need only $\mathrm{poly}(n, \log M, 1/\varepsilon)$ copies.

## Proof sketch

Reduce to distinguishing the maximally mixed state from $\rho_x = 2^{-n}(I + 3\varepsilon O_x)$ for a uniformly random index $x$. Model a memoryless adaptive protocol as a tree of single-copy POVMs; a likelihood-ratio bound shows that any such protocol needs $\Omega\bigl(1/(\varepsilon^2 \delta)\bigr)$ copies, where $\delta = \sup_{|\phi\rangle} \frac{2}{M}\sum_{i \le M/2} \langle \phi | O_i | \phi \rangle^2$. For the random family, an $\epsilon$-net over pure states, concentration for Haar-random states and a union bound give $\delta = O\bigl(2^{-n} + (\log M)/M\bigr)$ with constant probability, so that $1/\delta = \Omega(\min\{M/\log M,\ 2^n\})$. For $0.29 \le \varepsilon \le 0.40$ the same bound follows using the fixed perturbation $0.84\, O_x$ for even $M$: $0.84 > 2\varepsilon$ and the testing lower bound at $0.28$ is $\Omega(1/\delta) = \Omega\bigl(1/(\delta\varepsilon^2)\bigr)$ on this interval. Pad by zero for odd $M$. The separate bound for Pauli observables comes from a different family. Upper bounds with memory come from the Bădescu-O'Donnell algorithm.

## Depends on

- [The shadow tomography problem](shadow-tomography-problem.md)

## Proof depends on

- [Bădescu-O'Donnell: shadow tomography with log-squared dependence on the number of observables](improved-shadow-tomography-sample-complexity.md)

## Sources

- Sitan Chen, Jordan Cotler, Hsin-Yuan Huang, Jerry Li, "Exponential separations between learning with and without quantum memory", FOCS (2021); arXiv:2111.05881v2, Theorem 5.5, Lemma 5.6 and Corollary 5.7 with equation (110). The range $\varepsilon < 0.29$ is not in these statements; it is assumed in proving Theorem 5.5, in the text after equation (88). The step to odd $M$ is added here.
