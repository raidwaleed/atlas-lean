# Law of uniform seniority for joint lives under Makeham mortality

Let $A \ge 0$, $B > 0$ and $c > 1$ be real numbers. *Makeham's law* with these constants says that the force of mortality at age $z \ge 0$ is $A + B c^z$; for $A = 0$ it is *Gompertz's law*. A life aged $x \ge 0$ that follows Makeham's law survives a further time $t \ge 0$ with probability

$$
S_x(t) = \exp\left( -\int_0^t (A + B c^{x+s}) \, ds \right).
$$

Let $n \ge 1$, and let $T_1, \dots, T_n$ be the future lifetimes of $n$ lives aged $x_1, \dots, x_n \ge 0$ that follow Makeham's law with the same constants $A$, $B$ and $c$: they are independent random variables with $P(T_i > t) = S_{x_i}(t)$ for all $t \ge 0$. Define the real number $w$ by

$$
c^w = \frac{1}{n} \sum_{i=1}^n c^{x_i}.
$$

Then $\min_i x_i \le w \le \max_i x_i$, and for all $t \ge 0$

$$
P(\min(T_1, \dots, T_n) > t) = S_w(t)^n,
$$

so the time until the first death has the same law as for $n$ independent lives that all have age $w$. Moreover, the difference

$$
w - x_1 = \log_c \left( \frac{1}{n} \sum_{i=1}^n c^{x_i - x_1} \right)
$$

depends on the ages only through the differences $x_i - x_1$; this is the *law of uniform seniority*. If $A = 0$, then also $P(\min(T_1, \dots, T_n) > t) = S_z(t)$ for all $t \ge 0$, where $z = w + \log_c n$, so that under Gompertz's law the time until the first death has the same law as the future lifetime of one life aged $z$.

## Expansion

The integral of the force of mortality over $[x, x + t]$ is $A t + \frac{B}{\ln c} c^x (c^t - 1)$, in which the age $x$ occurs only in the factor $c^x$. By independence, the probability that all $n$ lives survive the time $t$ is the product of the $n$ survival probabilities. It therefore depends on the ages only through the sum of the numbers $c^{x_i}$, which is $n c^w = c^z$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Bowers, Gerber, Hickman, Jones and Nesbitt for the joint-life status under the laws of Gompertz and Makeham and for the law of uniform seniority, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. L. Bowers, H. U. Gerber, J. C. Hickman, D. A. Jones, C. J. Nesbitt, *Actuarial Mathematics*, 2nd ed., Society of Actuaries, 1997 (not read; unverified).
