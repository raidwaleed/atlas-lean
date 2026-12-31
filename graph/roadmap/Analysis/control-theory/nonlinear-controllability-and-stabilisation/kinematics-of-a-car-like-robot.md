# Kinematics of a car-like robot

Let $\ell\in\mathbb R$, and let $g_1,g_2$ be the [drive and steering fields](drive-and-steering-fields-of-a-car-like-robot.md) of a car-like robot with wheelbase $\ell$, with their conventions for $\ell=0$ and $\cos\psi=0$. For all $v,w\in\mathbb R$ and every configuration $q=(\varphi,x,y,\psi)\in\mathbb R^4$,

$$
v\,g_1(q)+w\,g_2(q)=\Big(\frac{v\tan\psi}{\ell},\ v\cos\varphi,\ v\sin\varphi,\ w\Big).
$$

So the control system $\dot q=v\,g_1(q)+w\,g_2(q)$ with the forward speed $v$ and the steering rate $w$ as controls reads

$$
\dot\varphi=\frac{v\tan\psi}{\ell},\qquad\dot x=v\cos\varphi,\qquad\dot y=v\sin\varphi,\qquad\dot\psi=w.
$$

See [Attainable turning rates of a car-like robot](attainable-turning-rates-of-a-car-like-robot.md), [Curvature bound from the steering limit of a car-like robot](curvature-bound-from-the-steering-limit-of-a-car-like-robot.md) and [Controllability of a car-like robot within the steering limit](kinematics-turning-radius-and-controllability-of-a-car-like-robot.md).

## Remarks

The first three equations are those of the [unicycle](the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md) with forward speed $v$ and turning rate $\omega=v\tan\psi/\ell$. If the steering angle itself is used as a control, the planar motion is therefore that of a unicycle with these two inputs. This is not part of the formal statement.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: the kinematics (13.16), p. 525, the conversion (13.17) between $(v,\psi)$ and $(v,\omega)$ and the simplified model (13.18), pp. 525–526.
