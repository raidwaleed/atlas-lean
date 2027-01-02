# Drive and steering fields of a car-like robot

A configuration $q=(\varphi,x,y,\psi)\in\mathbb R^4$ of a car-like robot consists of the heading $\varphi$, the position $(x,y)$ of the midpoint of the rear axle and the steering angle $\psi$ of a virtual front wheel. Let $\ell\in\mathbb R$ be the wheelbase. The drive field $g_1$ and the steering field $g_2$ are the vector fields on $\mathbb R^4$ given by

$$
g_1(q)=\Big(\frac{\tan\psi}{\ell},\cos\varphi,\sin\varphi,0\Big),\qquad g_2(q)=(0,0,0,1).
$$

By convention $\tan\psi=0$ when $\cos\psi=0$, and $\tan\psi/\ell=0$ when $\ell=0$, so both fields are defined on all of $\mathbb R^4$ for every real $\ell$.

See [Kinematics of a car-like robot](kinematics-of-a-car-like-robot.md) for the equations of motion and [Controllability of a car-like robot within the steering limit](kinematics-turning-radius-and-controllability-of-a-car-like-robot.md) for the motions that the two fields generate.

## Remarks

For a robot $\ell>0$ and $|\psi|<\pi/2$, and the conventions play no role. This is not part of the definition.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: the kinematics (13.16), p. 525.
