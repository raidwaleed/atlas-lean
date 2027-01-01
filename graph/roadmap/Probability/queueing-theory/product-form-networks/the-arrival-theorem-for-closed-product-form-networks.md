# The arrival theorem for closed product-form networks

In the closed network of [the Gordon–Newell product form](../closed-network-product-form/closed-network-product-form.md), with $N$ single-server first-come first-served exponential stations and $K \ge 1$ customers, fix a strictly positive solution $\Lambda$ of the closed traffic equations and consider the stationary regime with the product-form law of $\Lambda$. Let $\mu_i$ be the service rate of station $i$ and $p_{ij}$ the routing probabilities. At the end of a service at station $i$ after which the customer goes to station $j$ ($p_{ij}>0$; $j=i$ is allowed), in the stationary network, the numbers of the other customers at the stations have the product-form law for the same $\Lambda$ and $K-1$ customers; for $K=1$ they are all $0$. The same holds for the ends of all services at $i$, and of all services in the network. The law at these moments is their Palm law. The customer whose service ends thus sees the rest of the network in equilibrium as if it were not there, the counterpart for closed networks of Poisson arrivals seeing time averages in open ones.

## Remarks

The product form above is called the Gordon–Newell product form. For this law detailed balance need not hold: for one customer that moves around three stations in a fixed cyclic order it fails.

Let instead $\Lambda \ge 0$, not $0$, be a solution of the traffic equations that vanishes at some stations. Since $\Lambda_j = \sum_i \Lambda_i p_{ij}$, no customer goes from a station with $\Lambda_i > 0$ to one with $\Lambda_j = 0$. So the stations with $\Lambda_i > 0$ form a closed network of their own. If all $K$ customers are at these stations at some time, they stay there, the other stations are empty from then on, and the statement holds for this network with the values $\Lambda_i > 0$. Stationary laws with customers at the other stations are not covered. This is derived here.

## Proof sketch

Let $w(n)=\prod_i(\Lambda_i/\mu_i)^{n_i}$, let $G_K$ be the sum of $w$ over the states with $K$ customers, and let $\pi_K=w/G_K$ be the product-form law of $\Lambda$. Write $e_i$ for one customer at station $i$, and let $m$ be a state with $K-1$ customers. In the state $m+e_i$ services at $i$ that are followed by a move to $j$ end at the rate $\mu_i p_{ij}$, also for $j=i$. Their stationary intensity is $\pi_K(m+e_i)\mu_i p_{ij}=\Lambda_i p_{ij}w(m)/G_K$. Dividing by the sum over $m$ gives $w(m)/G_{K-1}$; the sums over $j$, or over $i$ and $j$, give the same law.

## Depends on

- [Stationary product form for a closed queueing network](../closed-network-product-form/closed-network-product-form.md)

## Expansion

This page becomes ready once this prerequisite is stated:

- the Palm law of the marked point process of the ends of services, returns to the same station included.

Compare the statement, which fixes one solution $\Lambda$ of the traffic equations and allows reducible routing, with the arrival theorem in Section 7.8 of Boxma's notes.

## Sources

The statement is derived here. The following references are for the model, the product form and the arrival theorem.

- W. J. Gordon and G. F. Newell, [“Closed Queuing Systems with Exponential Servers”](https://doi.org/10.1287/opre.15.2.254), *Operations Research* 15 (1967), pp. 254–265, for the original model and equilibrium-equation method described in the abstract.
- L. Breuer and D. Baum, *An Introduction to Queueing Theory and Matrix-Analytic Methods*, Springer (2005), [Chapter 5, §1, equations (5.2) and (5.4), and §2, pp. 83–85, equations (5.13)–(5.14)](https://doi.org/10.1007/1-4020-3631-0_5), for global versus detailed balance and the proof by closing the network (zero external arrival and exit rates).
- H. Daduna, *Stochastic Networks with Product Form Equilibrium*, *Handbook of Statistics* 19 (2001), [Definition 2.9, Theorem 2.10 and Remark 2.11, pp. 315–317](https://doi.org/10.1016/S0169-7161(01)19013-9), for the queue-length generator and dependence in the irreducible model.
- P. C. Kiessler, *Reversibility and Flows in Queueing Networks*, doctoral dissertation, Virginia Tech (1983), [Chapter V, §5.3, Theorem 3.2, and §5.4, pp. 89–92](https://vtechworks.lib.vt.edu/items/8782c4cf-9d74-4a96-b4a9-89c6636e868f), for the nonreversible one-customer closed network and the link between routing and queue-length reversibility.
- O. J. Boxma, *Stochastic Performance Modelling*, lecture notes, Eindhoven University of Technology, January 5, 2017, <https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf>, Section 7.8 (the arrival theorem of Lavenberg and Reiser, also due to Sevcik and Mitrani, and Remark 7.14).
