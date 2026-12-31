# Total angular momentum under the Störmer–Verlet method

Let $N \ge 1$ particles in $\mathbb{R}^3$ have masses $m_1, \dots, m_N > 0$, positions $q = (q_1, \dots, q_N)$ and velocities $v = (v_1, \dots, v_N)$. For $i \ne j$ let $\varphi_{ij} : [0, \infty) \to \mathbb{R}$ be any functions with $\varphi_{ij} = \varphi_{ji}$, and let the particles move under the central pair forces

$$
\dot q_i = v_i, \qquad \dot v_i = f_i(q) = \frac{1}{m_i} \sum_{j \ne i} \varphi_{ij}(\|q_i - q_j\|)\,(q_i - q_j), \qquad 1 \le i \le N,
$$

where $\|\cdot\|$ is the Euclidean norm. Then every step $\Phi_h$, $h \in \mathbb{R}$, of the [Störmer–Verlet method](stormer-verlet-method.md) for this system preserves the total angular momentum

$$
J(q, v) = \sum_{i=1}^N m_i\, q_i \times v_i ,
$$

that is, $J(\Phi_h(q, v)) = J(q, v)$ for all $q, v \in (\mathbb{R}^3)^N$.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on

- [First integrals preserved by the Störmer–Verlet method](first-integrals-preserved-by-the-stormer-verlet-method.md): part 2, for each component of $J$.

## Proof sketch

For $e \in \mathbb{R}^3$, $e \cdot J(q, v) = \sum_i m_i\, v_i \cdot (e \times q_i) = v^{\mathsf T} C q$, where $C$ is the block diagonal matrix whose $i$th block sends $y$ to $m_i\, e \times y$. This $C$ is skew-symmetric, so $v^{\mathsf T} C v = 0$. Moreover

$$
f(q)^{\mathsf T} C q = e \cdot \sum_{i} q_i \times m_i f_i(q) = -\,e \cdot \sum_{i \ne j} \varphi_{ij}(\|q_i - q_j\|)\; q_i \times q_j = 0 ,
$$

because exchanging $i$ and $j$ changes the sign of each term.

## Remarks

The value $\varphi_{ij}(0)$ plays no role, since it multiplies the zero vector. Newtonian attraction with gravitational constant $\gamma$ is the case $\varphi_{ij}(r) = -\gamma m_i m_j / r^3$ for $r > 0$. These remarks are not part of the statement.

## Related topics

- [Angular momentum from rotation invariance](../../../../Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/angular-momentum-from-rotation-invariance.md): conservation along the exact solutions, for a potential of class $C^2$.
- [Noether integrals of configuration symmetries under the Störmer–Verlet method](noether-integrals-under-the-stormer-verlet-method.md)

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 3, Theorem 3.5 and its proof (first integrals $v^{\mathsf T}(Cq + c)$), with the $N$-body system of Example 3.2. <https://hal.science/hal-04957214>
