# Local elastic stiffness of a space frame member

Take a straight prismatic member of length $L>0$ with positive axial rigidity $EA$, torsional rigidity $GJ$ and bending rigidities $EI_y,EI_z$ about its two transverse principal axes. Use right-handed local axes with $x$ directed from end 1 to end 2 and $y$, $z$ along the principal axes. At each end $i$ write the translations as $(u_i,v_i,w_i)$ and the infinitesimal rotations about the three axes as $(\theta_{xi},\theta_{yi},\theta_{zi})$.

Use the linear elastic part only, with both shear flexibility parameters set to zero. Let $A(C,L)$ denote the [stiffness matrix of a two-node axial element](../stiffness-method-for-beams-and-frames/axial-stiffness.md) with axial rigidity $C$, and let $B(C,L)$ denote the [stiffness matrix of an Euler–Bernoulli beam element](../stiffness-method-for-beams-and-frames/beam-stiffness.md) with flexural rigidity $C$, in the coordinates deflection and slope at each end, in that order:

$$
A(C,L)=\frac{C}{L}\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\qquad
B(C,L)=\frac{C}{L^3}\begin{pmatrix}12&6L&-12&6L\\6L&4L^2&-6L&2L^2\\-12&-6L&12&-6L\\6L&2L^2&-6L&4L^2\end{pmatrix}.
$$

Let $D=\operatorname{diag}(1,-1,1,-1)$. The local elastic stiffness matrix $k$ of the member is the $12\times12$ matrix with the following four diagonal blocks. Entries between distinct blocks are zero.

| Ordered coordinates | Block |
| --- | --- |
| $(u_1,u_2)$ | $A(EA,L)$ |
| $(\theta_{x1},\theta_{x2})$ | $A(GJ,L)$ |
| $(v_1,\theta_{z1},v_2,\theta_{z2})$ | $B(EI_z,L)$ |
| $(w_1,\theta_{y1},w_2,\theta_{y2})$ | $D^{\mathsf T}B(EI_y,L)D$ |

The signs in $D$ use the convention that the slope of the $w$ displacement is minus the rotation about $y$.

## Sources

- Henri Gavin, [*Geometric Stiffness Effects in 2D and 3D Frames*](https://people.duke.edu/~hpgavin/cee421/frame-finite-def.pdf), Duke University, CEE 421L, Fall 2012, revision of 28 April 2025, §1, pp. 2–3, for bending without shear deformation; Figure 3 and equations (22)–(25), pp. 9–11, for the coordinates and rotation signs; §6, p. 12, for the elastic matrix, here specialized to $\Phi_y=\Phi_z=0$.
