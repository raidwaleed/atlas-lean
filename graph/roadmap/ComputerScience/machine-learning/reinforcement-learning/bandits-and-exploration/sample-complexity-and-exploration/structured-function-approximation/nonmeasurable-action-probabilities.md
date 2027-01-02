# Full support does not replace measurability of action probabilities

In a two-stage linear MDP, the first-stage action values can fail to exist even when the
probabilities assigned to both actions are everywhere positive and arbitrarily close to $1/2$.

Take the Borel state space $\mathbb R$ and the discrete action space $\{a,b\}$. Write $e_1,e_2$
for the standard basis of $\mathbb R^2$ and $m=(e_1+e_2)/2$. Set $\phi(x,a)=e_1$ for every
state $x$, $\phi(x,b)=e_2$ for $x\ne 2$ and $\phi(2,b)=m$. The rewards are $r_1=0$ and
$r_2=\phi_1$, the first feature coordinate. At both stages the transition law at $(x,c)$ is

$$
P(\cdot\mid x,c)=\phi_1(x,c)\,\delta_0+\phi_2(x,c)\,U,
$$

where $\delta_0$ is the point mass at zero and $U$ is the uniform law on $[0,1]$.
This is a [linear MDP](linear-mdp.md).

There exists a non-Lebesgue-measurable set $N\subseteq[0,1)$ containing $0$. For any such $N$
and any $0<t<1/2$, assign equal probabilities to the two actions at stage one. At stage two,
assign probabilities $p(y)$ and $1-p(y)$ to $a$ and $b$ at state $y$, where

$$
p(y)=t+(1-2t)\mathbf{1}_N(y).
$$

This second assignment is nonmeasurable, not a stochastic kernel. Define the pointwise mean reward
$V_2(y)=p(y)r_2(y,a)+(1-p(y))r_2(y,b)$. The integral

$$
Q_1(x,c)=\int_{\mathbb R}V_2(y)\,P(dy\mid x,c)
$$

exists exactly when $\phi_2(x,c)=0$, even allowing measurability for the completed transition law.
With the convention that a nonintegrable function has integral zero, $Q_1$ takes the values
$1-t,0,0$ at features $e_1,e_2,m$, respectively, and is not linear in $\phi$.
In particular, $p=1/4+\mathbf{1}_N/2$ gives $3/4,0,0$.

## Depends on

- [Linear MDP](linear-mdp.md)

## Proof depends on

- [Features in the probability simplex give linear MDPs](../is-linear-mdp-of-simplex.md)
- [Vitali's theorem](../../../../../../MeasureTheory/measures/vitali-set/vitali-nonmeasurable.md)

## Expansion

Characterize all assignments $p:\mathbb R\to[0,1]$ for which $Q_1$ in this model is linear in
$\phi$ under the zero convention.

## Sources

- The [deterministic example](linear-action-values-need-a-measurable-policy.md) supplies the model.
  The result for randomized choices is derived here.
