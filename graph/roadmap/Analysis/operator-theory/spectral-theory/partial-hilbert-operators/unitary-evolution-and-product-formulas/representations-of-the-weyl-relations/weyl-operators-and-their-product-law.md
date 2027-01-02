# Weyl operators and their product law

Let $(U,V)$ be a representation of the Weyl relations for $n\ge1$ degrees of freedom on a complex Hilbert space $H$, so that $U(a)V(b)=e^{-ia\cdot b}V(b)U(a)$ for $a,b\in\mathbb{R}^n$. Its *Weyl operators* are

$$
W(a,b)=e^{ia\cdot b/2}\,U(a)V(b)\qquad(a,b\in\mathbb{R}^n).
$$

Every $W(a,b)$ is unitary, $W(a,0)=U(a)$ and $W(0,b)=V(b)$, and for all $a,b,a',b'\in\mathbb{R}^n$

$$
W(a,b)\,W(a',b')=e^{-i(a\cdot b'-b\cdot a')/2}\,W(a+a',b+b').
$$

In particular $W(0,0)=I$ and $W(a,b)^*=W(-a,-b)$. For each $x\in H$ the map $(a,b)\mapsto W(a,b)x$ from $\mathbb{R}^n\times\mathbb{R}^n$ to $H$ is norm-continuous.

## Depends on

- [Representation of the Weyl relations](representation-of-the-weyl-relations.md)

## Proof depends on

- [Continuous apply](../../../../../operator-algebras/c-star-dynamical-systems/covariant-representation/continuous-apply.md), for the continuity in $(a,b)$ jointly.

## Related topics

- [Weyl displacement operators and phase-space commutation relations](../../../../../../QuantumInformation/quantum-error-correction/bosonic-codes/weyl-displacement-operators-and-phase-space-commutation.md) — the operators $W(u,v)=D\bigl((u+iv)/\sqrt2\bigr)$ of the Schrödinger representation with one degree of freedom.

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.3, the identities for the Weyl operators $W_k=e^{\pi ix\cdot y}T_xM_y$, $k=(x,y)$, with $T_xM_y=e^{-2\pi ix\cdot y}M_yT_x$: for $U(a)=\rho(T_a)$ and $V(b)=\rho(M_{b/(2\pi)})$, $W(a,b)$ is $\rho(W_k)$ with $k=(a,b/(2\pi))$.
- Jan Dereziński, "Introduction to Representations of the Canonical Commutation and Anticommutation Relations", in *Large Coulomb Systems*, Lecture Notes in Physics 695, Springer, 2006, 63–143, cited from Preprint ESI 1741 (2005), §3.1, (9)–(12).
