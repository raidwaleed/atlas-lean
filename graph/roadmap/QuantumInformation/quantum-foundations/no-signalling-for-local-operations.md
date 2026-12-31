# No-signalling for local operations

Let $X$, $Y$ and $Y'$ be nonempty finite index sets. Let $\rho$ be a state on $X \otimes Y$, that is, a positive
semidefinite complex matrix of trace one whose rows and columns are indexed by $X \times Y$. Let $\Psi$ be a
[quantum channel](../quantum-operations/quantum-channel.md) from $Y$ to $Y'$, that is, a completely positive and trace-preserving
linear map from complex $Y \times Y$ matrices to complex $Y' \times Y'$ matrices. Then

$$\mathrm{Tr}_{Y'}((\mathrm{id}_X \otimes \Psi)(\rho)) = \mathrm{Tr}_Y(\rho).$$

Here $\mathrm{Tr}_Y$ and $\mathrm{Tr}_{Y'}$ are the
[partial traces over the second factor](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md) of
$X \otimes Y$ and $X \otimes Y'$, so that $\mathrm{Tr}_Y(\rho)_{x x'} = \sum_{y \in Y} \rho_{(x, y), (x', y)}$, and likewise
for $Y'$. The map $\mathrm{id}_X \otimes \Psi$ is the linear map with
$(\mathrm{id}_X \otimes \Psi)(A \otimes B) = A \otimes \Psi(B)$ for every $X \times X$ matrix $A$ and every $Y \times Y$ matrix
$B$. In other words, the reduced state on $X$ is unchanged.

## Remarks

The channel $\Psi$ can be, for example, a measurement of $Y$ whose outcome is recorded in a classical register that is part
of $Y'$. The invariant is the unconditioned marginal; the state of $X$ conditioned on a particular outcome of a measurement on
$Y$ can differ from $\mathrm{Tr}_Y(\rho)$. The two factors can be exchanged: a quantum channel applied to $X$ alone leaves the
reduced state on $Y$ unchanged. None of these remarks is part of the formal statement.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 2.1.3, equation (2.33) (the partial trace is the identity tensored with the trace on the traced-out factor) and Definition 2.13 (channels are completely positive and trace preserving), from which the identity follows. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Chapter 18, Exercise 7 (a local unitary on one half of an entangled pure state gives no information to the other party). <https://arxiv.org/pdf/1907.09415v6>
