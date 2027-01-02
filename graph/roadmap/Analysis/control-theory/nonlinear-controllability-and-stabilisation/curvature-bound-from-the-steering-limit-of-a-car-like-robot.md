# Curvature bound from the steering limit of a car-like robot

Let $\ell>0$ be the wheelbase and $0<\psi_{\max}<\pi/2$ the steering limit of a car-like robot, and put $r_{\min}=\ell/\tan\psi_{\max}$. For every heading $\varphi\in\mathbb R$, every speed $v\ne0$ and every steering angle $|\psi|\le\psi_{\max}$,

$$
\sqrt{(v\cos\varphi)^2+(v\sin\varphi)^2}=|v|\qquad\text{and}\qquad\frac{|v\tan\psi/\ell|}{|v|}=\frac{|\tan\psi|}{\ell}\le\frac1{r_{\min}}.
$$

See [Kinematics of a car-like robot](kinematics-of-a-car-like-robot.md) for the velocity $(v\cos\varphi,v\sin\varphi)$ and the turning rate $v\tan\psi/\ell$, and [Circular arcs that a car-like robot can drive](circular-arcs-of-a-car-like-robot.md) for arcs of a given radius.

## Remarks

The first quantity is the speed of the midpoint of the rear axle. The quotient of the absolute turning rate by this speed is the curvature of its path. So the path has curvature at most $1/r_{\min}$, with equality for $|\psi|=\psi_{\max}$, and $r_{\min}$ is called the minimum turning radius. Conversely, for every $0\le\kappa\le1/r_{\min}$, speed $1$ and the constant steering angle $\arctan(\ell\kappa)$ give a path of curvature $\kappa$: a circle of radius $1/\kappa$ for $\kappa>0$, a straight line for $\kappa=0$. This is not part of the formal statement.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: Ackermann steering and the minimum turning radius $r_{\min}$ (Figure 13.10), and the kinematics (13.16) with steering limit $|\psi|\le\psi_{\max}$, p. 525.
