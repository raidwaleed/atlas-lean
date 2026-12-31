# Nested logit choice probabilities

Let $n\ge2$, and let the set of alternatives $\{1,\dots,n\}$ be partitioned into nonempty sets $N_1,\dots,N_K$, called nests, where $K\ge1$. Give each nest a dissimilarity parameter $\lambda_k$ with $0<\lambda_k\le1$. For $y\in[0,\infty)^n$ let

$$
G(y)=\sum_{k=1}^K\Bigl(\sum_{i\in N_k}y_i^{1/\lambda_k}\Bigr)^{\lambda_k}.
$$

Then $F(\varepsilon)=\exp\bigl(-G(e^{-\varepsilon_1},\dots,e^{-\varepsilon_n})\bigr)$, for $\varepsilon\in\mathbb{R}^n$, is the joint distribution function of a random vector in $\mathbb{R}^n$. Let $\varepsilon=(\varepsilon_1,\dots,\varepsilon_n)$ be a random vector with this distribution function, let $v\in\mathbb{R}^n$, and let $U_i=v_i+\varepsilon_i$ be the utility of alternative $i$. For $k=1,\dots,K$ write

$$
S_k=\sum_{j\in N_k}e^{v_j/\lambda_k}.
$$

Then for every nest $N_k$ and every alternative $i\in N_k$,

$$
\Pr\bigl(U_i>U_j\text{ for all }j\ne i\bigr)=\frac{e^{v_i/\lambda_k}}{S_k}\cdot\frac{S_k^{\lambda_k}}{\sum_{l=1}^K S_l^{\lambda_l}} .
$$

## Remarks

[McFadden generalized extreme value models are random utility](mcfadden-gev-random-utility.md) gives the choice probabilities for a general function $G$ and names the function above as the one of nested logit. The page here states the probabilities for this function explicitly.

## Expansion

The function $G$ satisfies the conditions of McFadden's theorem; the condition $\lambda_k\le1$ gives the signs of its mixed partial derivatives. The expected maximum of the $U_i$ is $\ln G(e^{v_1},\dots,e^{v_n})$ plus Euler's constant, and its gradient gives the probabilities. The theorem gives the probability $y_i\,\partial_iG(y)/G(y)$ at $y_j=e^{v_j}$, and for $i\in N_k$ the numerator is $e^{v_i/\lambda_k}S_k^{\lambda_k-1}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in McFadden's chapter for the nested logit choice probabilities, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [McFadden generalized extreme value models are random utility](mcfadden-gev-random-utility.md)

## Sources

- McFadden, D. (1978), Modelling the choice of residential location, in Karlqvist, Lundqvist, Snickars and Weibull (eds.), Spatial Interaction Theory and Planning Models, North-Holland (not read; unverified).
