# Batch normalisation of a neuron's pre-activations by the mean and the positive variance of the current batch, with no constant added, is invariant under positive scaling of the weights

Let $d, m \ge 1$ and let $x_1, \dots, x_m \in \mathbb{R}^d$ be a batch of inputs. For a weight vector $w \in \mathbb{R}^d$ let

$$a(w) = \frac{1}{m} \sum_{i=1}^{m} \langle w, x_i \rangle, \qquad v(w) = \frac{1}{m} \sum_{i=1}^{m} \bigl( \langle w, x_i \rangle - a(w) \bigr)^2$$

be the mean and the variance of the pre-activations $\langle w, x_i \rangle$ over the batch, and let $U = \{ w \in \mathbb{R}^d : v(w) > 0 \}$. For $w \in U$ the batch-normalised pre-activations, without a constant added to the variance, are

$$z_i(w) = \frac{\langle w, x_i \rangle - a(w)}{\sqrt{v(w)}} \qquad (1 \le i \le m).$$

Then for every $w \in U$ and every real $c > 0$ we have $c w \in U$ and $z_i(c w) = z_i(w)$ for all $i$.

So a function on $U$ that depends on $w$ only through $z_1(w), \dots, z_m(w)$ takes the same value at $w$ and at $c w$.

## Expansion

The mean $a$ is linear in $w$ and the variance satisfies $v(c w) = c^2 v(w)$, so numerator and denominator are both multiplied by $c$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Ioffe and Szegedy for the invariance of batch normalisation under scaling of the weights, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Ioffe and C. Szegedy, "Batch normalization: accelerating deep network training by reducing internal covariate shift", *Proceedings of the 32nd International Conference on Machine Learning* (ICML 2015), PMLR 37, 448–456 (not read; unverified).
