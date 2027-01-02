# Controllability of a car-like robot within the steering limit

Let $\ell>0$ be the wheelbase and $0<\psi_{\max}<\pi/2$ the steering limit of a car-like robot, and let $g_1,g_2$ be its [drive and steering fields](drive-and-steering-fields-of-a-car-like-robot.md). Let $p$ and $p'$ be two configurations in

$$
\Omega=\{(\varphi,x,y,\psi)\in\mathbb R^4:|\psi|<\psi_{\max}\},
$$

and let $T>0$. Then there are measurable functions $v,w:\mathbb R\to\mathbb R$, bounded on $[0,T]$, and a continuous trajectory $q:[0,T]\to\Omega$ with $q(0)=p$, $q(T)=p'$ and

$$
q(t)=p+\int_0^t\big(v(s)\,g_1(q(s))+w(s)\,g_2(q(s))\big)\,ds\qquad\text{for all }t\in[0,T].
$$

See [Kinematics of a car-like robot](kinematics-of-a-car-like-robot.md) for these equations in coordinates, and [Lie algebra rank condition for a car-like robot](lie-algebra-rank-condition-for-a-car-like-robot.md) for the condition behind the result.

## Remarks

- The integral equation is the control system $\dot q=v\,g_1(q)+w\,g_2(q)$ with the forward speed $v$ and the steering rate $w$ as controls, in the sense of Carathéodory. The trajectory stays strictly inside the steering limit.
- The statement gives no bound on $|v|$ or $|w|$ that is uniform in the configurations, and it allows backward motion, $v<0$.

These remarks are not part of the formal statement.

## Proof sketch

The set $\Omega$ is open and convex, hence connected, both fields are smooth on it, and the Lie algebra rank condition holds at each of its points. The [Rashevskii–Chow theorem](rashevskii-chow.md) gives the control and the trajectory.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: the kinematics (13.16) with steering limit $|\psi|\le\psi_{\max}$, p. 525; and Theorem 13.7 on the Lie algebra rank condition, p. 535.

## Related topics

- [Curvature bound from the steering limit of a car-like robot](curvature-bound-from-the-steering-limit-of-a-car-like-robot.md)
- [Circular arcs that a car-like robot can drive](circular-arcs-of-a-car-like-robot.md)
- [The unicycle satisfies the Lie algebra rank condition and is controllable](the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md)
