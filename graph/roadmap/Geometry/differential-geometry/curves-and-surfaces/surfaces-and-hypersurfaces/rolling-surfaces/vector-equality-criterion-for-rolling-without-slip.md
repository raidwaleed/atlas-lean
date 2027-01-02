# Vector equality criterion for rolling without slip

Let $M,S\subseteq\mathbb R^n$ be smooth embedded submanifolds without boundary of the same
dimension. Prescribe smooth paths $x:I\to M$ and $y:I\to S$ on an interval $I$ of positive
length. Fix $a\in I$ and $A_0\in O(n)$ with $A_0T_{x(a)}M=T_{y(a)}S$. Consider the
[unique contact motion](contact-motion-along-two-given-tracks.md) $A:I\to O(n)$ along $x,y$
that neither twists nor wobbles and satisfies $A(a)=A_0$.

The motion $A$ does not slip if and only if

$$
U_y(a,t)\dot y(t)=A_0 U_x(a,t)\dot x(t)\qquad\text{for every }t\in I .
$$

Here $U_x(a,t)$ and $U_y(a,t)$ transport tangent vectors from $t$ back to $a$ along the two
tracks. The equality is in $T_{y(a)}S$ and uses no normal transport. For a fixed initial
alignment, equality of the two norms at every time does not suffice in general.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md), for the no-slip condition
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md), for the tangent transports
- [Two given tracks and an initial alignment determine a contact motion without twist or wobble](contact-motion-along-two-given-tracks.md)

## Proof depends on

- [Transport of the velocity defect back to initial contact](transport-of-the-velocity-defect-back-to-initial-contact.md)

## Expansion

Compare the criterion with the cited remarks, keeping the initial alignment fixed when
comparing velocity vectors with speeds.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.3, Remarks 3.32–3.33 (not read; unverified) and (3.19), p. 158 (not read; unverified), for the question and the notation.
- The criterion is derived here.
