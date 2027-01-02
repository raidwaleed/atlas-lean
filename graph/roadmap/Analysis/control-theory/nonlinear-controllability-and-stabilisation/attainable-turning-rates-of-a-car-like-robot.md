# Attainable turning rates of a car-like robot

Let $\ell>0$ be the wheelbase and $0<\psi_{\max}<\pi/2$ the steering limit of a car-like robot, and let $v,\omega\in\mathbb R$. There is a steering angle $\psi$ with

$$
|\psi|\le\psi_{\max}\qquad\text{and}\qquad\omega=\frac{v\tan\psi}{\ell}
$$

if and only if

$$
|\omega|\le\frac{|v|\tan\psi_{\max}}{\ell}.
$$

In particular, at rest ($v=0$) the only turning rate of this form is $\omega=0$.

See [Turning-rate form of the steering limit of a car-like robot](turning-rate-form-of-the-steering-limit-of-a-car-like-robot.md) for the same bound at a given steering angle, and [Kinematics of a car-like robot](kinematics-of-a-car-like-robot.md) for the turning rate $v\tan\psi/\ell$.

## Proof sketch

The tangent is increasing on $(-\pi/2,\pi/2)$, which gives the bound for $|\psi|\le\psi_{\max}$. Conversely, for $v\ne0$ take $\psi=\arctan(\omega\ell/v)$, and for $v=0$ take $\psi=0$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: the steering limit $|\psi|\le\psi_{\max}$, p. 525, and the conversion (13.17) between $(v,\psi)$ and $(v,\omega)$, pp. 525–526.
