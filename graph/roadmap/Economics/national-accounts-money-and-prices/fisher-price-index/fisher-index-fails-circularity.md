# A two-good counterexample to circularity of the Fisher price index

For a nonempty finite list of goods and two periods $s$ and $t$ with price vectors $p^s, p^t$ and quantity vectors $q^s, q^t$, all with strictly positive coordinates, let $P_F(s,t)$ be the [Fisher price index](fisher-index.md) with base period $s$ and current period $t$:

$$
P_F(s,t)=\sqrt{\frac{p^t\cdot q^s}{p^s\cdot q^s}\cdot\frac{p^t\cdot q^t}{p^s\cdot q^t}} .
$$

Take two goods and three periods $0, 1, 2$ with

$$
p^0=(1,1),\quad p^1=(2,1),\quad p^2=(1,1),\qquad q^0=(4,1),\quad q^1=(4,1),\quad q^2=(1,3).
$$

Then

$$
P_F(0,1)=\frac95,\qquad P_F(1,2)=\frac23,\qquad P_F(0,2)=1,
$$

so $P_F(0,1)\,P_F(1,2)=\frac65\ne P_F(0,2)$. Hence the circularity test, which requires $P_F(0,1)\,P_F(1,2)=P_F(0,2)$ for all strictly positive prices and quantities of three periods, fails for the Fisher price index.

## Remarks

[Inconsistency of Fisher's index tests](../../consumer-theory/demand-duality-and-comparative-statics/index-number-theory/fisher-tests-inconsistency.md) states that, with at least two goods, no price index satisfies circularity, proportionality and factor reversal together. The page here gives explicit data for one index.

## Expansion

The proof is a computation: from period $0$ to period $1$ the Laspeyres and Paasche indices are both $\frac95$, from period $1$ to period $2$ they are $\frac59$ and $\frac45$, and from period $0$ to period $2$ they are both $1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fisher's book for the failure of the circular test for his ideal index, compare the statement with it and give the place.

## Depends on

- [Fisher index as the geometric mean of Laspeyres and Paasche](fisher-index.md)

## Proof depends on

None.

## Sources

- I. Fisher, *The Making of Index Numbers*, Houghton Mifflin, 1922 (not read; unverified).
