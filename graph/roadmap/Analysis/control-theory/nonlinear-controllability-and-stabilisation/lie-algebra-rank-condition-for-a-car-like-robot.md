# Lie algebra rank condition for a car-like robot

Let $\ell>0$, and let $g_1,g_2$ be the [drive and steering fields](drive-and-steering-fields-of-a-car-like-robot.md) of a car-like robot with wheelbase $\ell$. At every configuration $q=(\varphi,x,y,\psi)\in\mathbb R^4$ with $|\psi|<\pi/2$, the values at $q$ of $g_1$, $g_2$ and all their iterated Lie brackets span $\mathbb R^4$. In other words, the [accessibility space](accessibility-space.md) of the driftless system $\dot q=v\,g_1(q)+w\,g_2(q)$ at $q$ is the whole space.

See [Bracket determinant of a car-like robot](bracket-determinant-of-a-car-like-robot.md) for four fields that suffice, and [Controllability of a car-like robot within the steering limit](kinematics-turning-radius-and-controllability-of-a-car-like-robot.md) for the use of this condition.

## Proof sketch

The values at $q$ of $g_1$, $g_2$, $[g_1,g_2]$ and $[g_1,[g_1,g_2]]$ are the columns of a matrix with nonzero determinant, so they are a basis of $\mathbb R^4$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Theorem 13.7 on the Lie algebra rank condition, p. 535.
