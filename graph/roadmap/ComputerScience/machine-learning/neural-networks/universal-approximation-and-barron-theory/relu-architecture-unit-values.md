# Unit values of a feedforward ReLU architecture

Let an [architecture](yarotsky-relu-architecture.md) with $d$ inputs be given. A *weight assignment* gives a real bias $b_u$ to every unit $u$ and a real weight $w_{uv}$ to every pair of units $u, v$; below, only the biases of units outside the first layer and the weights $w_{uv}$ for which there is a connection from $v$ to $u$ are used.

For an input $x = (x_1, \dots, x_d) \in \mathbb{R}^d$ the *value* $z_u \in \mathbb{R}$ of each unit $u$ is defined layer by layer. The unit $u$ with number $j$ in the first layer has the value $z_u = x_j$. Any other unit $u$ forms the affine expression

$$
s_u = b_u + \sum_{v} w_{uv} z_v,
$$

where $v$ runs over the units with a connection from $v$ to $u$, all of which lie in earlier layers; the sum is $0$ if there are none. Its value is

$$
z_u = \begin{cases}
\max(0, s_u) & \text{if } u \text{ is a hidden unit},\\
s_u & \text{if } u \text{ is the output unit}.
\end{cases}
$$

See [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md) for the function $s \mapsto \max(0, s)$.

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §2, equation (1), p. 5.
