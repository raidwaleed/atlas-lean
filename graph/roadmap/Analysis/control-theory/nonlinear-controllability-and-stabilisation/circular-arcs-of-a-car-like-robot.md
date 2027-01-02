# Circular arcs that a car-like robot can drive

Let $\ell>0$ be the wheelbase and $0<\psi_{\max}<\pi/2$ the steering limit of a car-like robot. Let $r\ne0$ and $a,b$ be real numbers, let $S\subseteq\mathbb R$ be a set of times, and let $\theta,v:\mathbb R\to\mathbb R$ be functions such that $\theta$ is differentiable with $\theta'(t)=v(t)/r$ at every $t\in S$, and $v(t)\ne0$ for some $t\in S$. Consider the curve

$$
x(t)=a+r\sin\theta(t),\qquad y(t)=b-r\cos\theta(t)
$$

on the circle with centre $(a,b)$ and radius $|r|$. There is a function $u:\mathbb R\to\mathbb R$ such that for every $t\in S$

$$
|u(t)|\le\psi_{\max},\qquad\theta'(t)=\frac{v(t)\tan u(t)}{\ell},\qquad x'(t)=v(t)\cos\theta(t),\qquad y'(t)=v(t)\sin\theta(t),
$$

if and only if

$$
|r|\ge\frac{\ell}{\tan\psi_{\max}}.
$$

See [Kinematics of a car-like robot](kinematics-of-a-car-like-robot.md) for these equations of motion with heading $\theta$ and steering angle $u$, and [Curvature bound from the steering limit of a car-like robot](curvature-bound-from-the-steering-limit-of-a-car-like-robot.md) for the bound $\ell/\tan\psi_{\max}$ as the minimum turning radius.

## Remarks

- The speed $v$ may vary, vanish and change its sign, and both signs of $r$ are allowed. At a time $t\in S$ with $v(t)>0$, $\theta'(t)$ has the sign of $r$.
- If the condition on $r$ holds, the constant steering angle $u=\arctan(\ell/r)$ can be taken.

These remarks are not part of the formal statement.

## Proof sketch

The equations for $x'$ and $y'$ follow from $\theta'=v/r$ by the chain rule. At a time with $v(t)\ne0$, the equation for $\theta'$ says $1/r=\tan u(t)/\ell$, and by [the attainable turning rates](attainable-turning-rates-of-a-car-like-robot.md) at speed one this has a solution with $|u(t)|\le\psi_{\max}$ if and only if $1/|r|\le\tan\psi_{\max}/\ell$. The constant angle $\arctan(\ell/r)$ then serves at every $t\in S$; where $v(t)=0$, both sides of the equation for $\theta'$ are zero.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017 (preprint, <http://modernrobotics.org>), Section 13.3.1.3, the car-like robot: Ackermann steering and the minimum turning radius $r_{\min}$ (Figure 13.10), and the kinematics (13.16) with steering limit $|\psi|\le\psi_{\max}$, p. 525.
