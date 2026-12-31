# Action of a qubit channel on the Bloch vector

A quantum channel on one qubit acts on the Bloch ball by an affine map.

Let $I$ be the $2\times2$ identity matrix, and let $\sigma_1,\sigma_2,\sigma_3$ be the Pauli matrices

$$
\sigma_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
\sigma_2=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
\sigma_3=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

For $r\in\mathbb C^3$ write $r\cdot\sigma=r_1\sigma_1+r_2\sigma_2+r_3\sigma_3$. A density matrix of a qubit is a positive semidefinite $2\times2$ complex matrix $\rho$ of trace $1$. It has the form $\rho=\frac12(I+r\cdot\sigma)$ for exactly one $r\in\mathbb R^3$, its *Bloch vector*, and $|r|\le1$. Every such $r$ occurs.

Let $\Phi$ be a [quantum channel](quantum-channel.md) on the $2\times2$ complex matrices with Kraus operators $A_1,\dots,A_m$, that is, $\Phi(X)=\sum_{k=1}^mA_kXA_k^*$ for every $X$, and $\sum_{k=1}^mA_k^*A_k=I$. For $1\le i,j\le3$ put

$$
T_{ij}=\tfrac12\operatorname{tr}\bigl(\sigma_i\,\Phi(\sigma_j)\bigr),\qquad
t_i=\tfrac12\operatorname{tr}\bigl(\sigma_i\,\Phi(I)\bigr).
$$

**Theorem.** The $3\times3$ matrix $T=(T_{ij})$ and the vector $t=(t_i)$ are real, and for all $a\in\mathbb C$ and $r\in\mathbb C^3$

$$
\Phi\bigl(\tfrac12(aI+r\cdot\sigma)\bigr)=\tfrac12\bigl(aI+(Tr+at)\cdot\sigma\bigr).
$$

In particular, $\Phi$ maps the density matrix with Bloch vector $r$ to the density matrix with Bloch vector $Tr+t$, so $|Tr+t|\le1$ for all $r\in\mathbb R^3$ with $|r|\le1$. The pair $(T,t)$ determines $\Phi$, and $t=0$ if and only if $\Phi(I)=I$.

## Depends on

- [Quantum channel](quantum-channel.md)
- [Bloch sphere representation and unitary torque equation of a two-level atom](../../Physics/atomic-and-quantum-physics/two-level-atoms-and-radiative-transitions/bloch-sphere-and-unitary-two-level-precession.md), for the Bloch vector of a density matrix

## Proof depends on

None.

## Expansion

The fact is standard. The form given here and its proof are derived here; no further steps need pages.

## Sources

- The form given here and its proof are derived here.
