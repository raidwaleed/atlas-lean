# Turning-rate form of the steering limit of a car-like robot

Let $\ell>0$ be the wheelbase and $0<\psi_{\max}<\pi/2$ the steering limit of a car-like robot, let $|\psi|<\pi/2$ and let $v\in\mathbb R$. Then

$$
\Big|\frac{v\tan\psi}{\ell}\Big|\le\frac{|v|\tan\psi_{\max}}{\ell}\qquad\Longleftrightarrow\qquad v=0\ \text{ or }\ |\psi|\le\psi_{\max}.
$$

See [Attainable turning rates of a car-like robot](attainable-turning-rates-of-a-car-like-robot.md) for the turning rates that the steering limit allows, and [Kinematics of a car-like robot](kinematics-of-a-car-like-robot.md) for the turning rate $v\tan\psi/\ell$.

## Remarks

For $v\ne0$ the bound on the turning rate is thus equivalent to $|\psi|\le\psi_{\max}$. At rest the turning rate is zero for every steering angle, and the bound says nothing about $\psi$. This is not part of the formal statement.

## Proof sketch

For $v\ne0$ divide by $|v|/\ell$. The claim becomes $|\tan\psi|\le\tan\psi_{\max}\Leftrightarrow|\psi|\le\psi_{\max}$, which holds since the tangent is odd and increasing on $(-\pi/2,\pi/2)$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: the steering limit $|\psi|\le\psi_{\max}$, p. 525, and the conversion (13.17) between $(v,\psi)$ and $(v,\omega)$, pp. 525–526.
