# Transport of the velocity defect back to initial contact

Let $M,S\subseteq\mathbb R^n$ be smooth embedded submanifolds without boundary of the same
dimension. Let $x:I\to M$ and $y:I\to S$ be smooth paths on an interval $I$ of positive length.
Fix $a\in I$ and $A_0\in O(n)$ with $A_0T_{x(a)}M=T_{y(a)}S$. Let $A:I\to O(n)$ be the
[unique contact motion along these tracks](contact-motion-along-two-given-tracks.md) with
$A(a)=A_0$ that neither twists nor wobbles.

At each $t\in I$ define the velocity defect $b(t)=\dot y(t)-A(t)\dot x(t)\in T_{y(t)}S$.
Write $U_x(a,t)$ and $U_y(a,t)$ for [tangent parallel transport](tangent-and-normal-parallel-transport.md)
from time $t$ back to $a$ on the respective tracks. Then in the fixed tangent space $T_{y(a)}S$,

$$
U_y(a,t)b(t)=U_y(a,t)\dot y(t)-A_0 U_x(a,t)\dot x(t) .
$$

In particular the norm of this difference is exactly $\|b(t)\|$ for every $t\in I$.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md), for the tangent transports
- [Two given tracks and an initial alignment determine a contact motion without twist or wobble](contact-motion-along-two-given-tracks.md)

## Proof depends on

- [Exact preservation of extended distances](../../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md), applied to the distance from the zero vector in the Euclidean tangent spaces

## Expansion

Separate the transport identity for the defect from the preservation of its magnitude.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.3, Remarks 3.32–3.33 (not read; unverified) and (3.19), p. 158 (not read; unverified), for the question and the notation.
- The velocity defect identity and the norm equality are derived here.
