# Aubin–Nitsche lemma, pointwise form

Let $H$ and $L$ be real inner product spaces, $B$ a bounded bilinear form on $H$ and $J : H \to L$ a
bounded linear map. Let $e, z, z_h \in H$ satisfy $B(e, z_h) = 0$ and $B(e, z) = \langle Je, Je\rangle$.
Then

$$\|Je\|^2 \le \|B\|\, \|e\|\, \|z - z_h\| .$$

The usual statement is the special case where $e$ satisfies Galerkin orthogonality,
$B(e, w_h) = 0$ for every $w_h$ in a linear subspace $V_h \subseteq H$, $z$ solves the adjoint
problem $B(v, z) = \langle Je, Jv\rangle$ for every $v \in H$, and $z_h \in V_h$.
