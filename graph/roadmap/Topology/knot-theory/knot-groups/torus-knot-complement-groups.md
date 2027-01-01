# The two core circles in a torus-knot complement

Let $m,n$ be positive coprime integers. Give the standard torus in $\mathbb R^3$ the circle coordinates

$$
T(v,w)=\big((2+\operatorname{Re}w)\operatorname{Re}v,\ (2+\operatorname{Re}w)\operatorname{Im}v,\ \operatorname{Im}w\big),\qquad |v|=|w|=1,
$$

and let $K=K_{m,n}$ be the knot parametrised there by $z\mapsto T(z^m,z^n)$, $|z|=1$. It is the image of the [standard $(m,n)$-torus curve](../distortion-of-knots/standard-torus-curve.md).

Let $S^3$ be the unit sphere in $\mathbb C^2$, and identify $\mathbb R^3\cup\{\infty\}$ with it by $\infty\mapsto(0,1)$ and

$$
x\mapsto\frac{1}{|x|^2+3}\big(2\sqrt3\,(x_1+ix_2),\ |x|^2-3+2\sqrt3\,ix_3\big)\qquad(x\in\mathbb R^3).
$$

For $0\le s\le1$ and $|v|=|w|=1$ put

$$
h(s,v,w)=\big(\sqrt{1-s^2}\,v,\ s\,\varphi(w)\big)\in S^3,\qquad \varphi(w)=\frac{1+2\operatorname{Re}w+i\sqrt3\operatorname{Im}w}{2+\operatorname{Re}w}.
$$

Here $\varphi$ is a homeomorphism of the unit circle onto itself, and $T(v,w)=h(\tfrac12,v,w)$. The circles $C_0(z)=(z,0)$ and $C_1(z)=(0,\varphi(z))$, $|z|=1$, are the core circles of the two solid tori $s\le\tfrac12$ and $s\ge\tfrac12$ in $S^3$.

Let $p,q$ be integers with $pm+qn=1$, namely the Bézout coefficients `Nat.gcdA m n` and `Nat.gcdB m n` of Mathlib, and put

$$
R(s,z)=h\big(s,\ (-1)^qz^m,\ (-1)^pz^n\big),\qquad 0\le s\le1,\ |z|=1.
$$

The values of $R$ lie in $S^3\setminus K$. Let $C(z)=R(\tfrac12,z)$, a closed curve on the torus, let $x_0=C(1)$, and let $G$ be the group with the [presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

$$G=\langle a,b\mid a^m=b^n\rangle.$$

**Theorem.**

1. For every $x\in\mathbb R^3\setminus K$, the inclusion of the [Euclidean complement](knot-complement.md) $\mathbb R^3\setminus K$ in the spherical complement $S^3\setminus K$ induces an isomorphism $\pi_1(\mathbb R^3\setminus K,x)\to\pi_1(S^3\setminus K,x)$.
2. For every $x\in\mathbb R^3\setminus K$, the [knot group](knot-group.md) $\pi_1(\mathbb R^3\setminus K,x)$ is isomorphic to $G$.
3. There is an isomorphism $G\to\pi_1(S^3\setminus K,x_0)$ that takes $a$ to the class of one positive turn of $C_0$ and $b$ to the class of one positive turn of $C_1$, each carried to $x_0$ along a path in $S^3\setminus K$, and that takes $a^m=b^n$ to the class of the loop $C$.
4. Let $Z=R([0,1]\times S^1)$. There is a homotopy from the identity of $S^3\setminus K$ to a map with values in $Z$, through maps $S^3\setminus K\to S^3\setminus K$ that fix every point of $Z$.

So in either ambient space the fundamental group of the complement has the presentation $\langle a,b\mid a^m=b^n\rangle$.

## Remarks

The source's claims beyond the statement above. In the mapping-cylinder model of the complement, one loop on the common circle of the two mapping cylinders maps to $m$ turns of the first core and $n$ turns of the second.

Derived here: the set $Z$ is this model. Its parts with $s\le\tfrac12$ and $s\ge\tfrac12$ are mapping cylinders of two maps of the common circle $C$ to the cores, since $R(0,z)=C_0((-1)^qz^m)$ and $R(1,z)=C_1((-1)^pz^n)$. Any other integers $p,q$ with $pm+qn=1$ give the same map $R$ or the map $(s,z)\mapsto R(s,-z)$.

## Proof sketch

For part 4, fix $z$ and consider the square of the points $h(s,\,z^me^{-2\pi iq\tau},\,z^ne^{2\pi ip\tau})$ with $0\le s,\tau\le1$. It meets $K$ only where $s=\tfrac12$ and $\tau\in\{0,1\}$. The square without these two points deformation retracts onto the union of its sides $s=0$ and $s=1$ and the segment $\tau=\tfrac12$, whose points lie in $Z$. These deformations can be chosen so that they fit together for all $z$.

By part 4, $S^3\setminus K$ has the fundamental group of $Z$. Cover $Z$ by its open parts with $s<\tfrac23$ and with $s>\tfrac13$. [A mapping cylinder deformation retracts onto its target](../../algebraic-topology/homotopy-theory/mapping-cylinders/deformation-retraction.md), and likewise the first part deformation retracts onto $C_0$ and the second onto $C_1$; their intersection deformation retracts onto $C$. So [all three have the fundamental group](../../not-yet-classified/fundamental-group-iso/mul-equiv-of-homotopy-equiv-at.md) of [the circle](../../algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md), and the class of $C$ becomes the $m$-th power of the generator of the first group and the $n$-th power of the generator of the second. The [Seifert–van Kampen theorem](../../not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md) gives part 3.

For part 1, the point $\infty$ has an open neighbourhood $B$ in $S^3\setminus K$ that is homeomorphic to $\mathbb R^3$. The space $\mathbb R^3\setminus K$ is path connected, since $S^3\setminus K$ is and a path between points other than $\infty$ can be moved off $\infty$ inside $B$. Then $S^3\setminus K$ is the union of the path-connected open sets $\mathbb R^3\setminus K$ and $B$, and $B$ and the intersection $B\setminus\{\infty\}$ are simply connected, so the Seifert–van Kampen theorem gives the isomorphism. Parts 1 and 3 give part 2, since $S^3\setminus K$ is path connected.

## Sources

- Allen Hatcher, *Algebraic Topology*, §1.2: [Example 1.24, pp. 47–49](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=56) (PDF pp. 56–58), for the presentation, the core-circle construction and its proof; [Theorem 1.20, p. 43](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=52) (PDF p. 52), van Kampen's theorem.
