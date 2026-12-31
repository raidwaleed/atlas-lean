# A failure sees the repair queue with one fewer machine

Consider $N\ge1$ machines, failure rate $\lambda>0$ per working machine, and a single repairer
of rate $\mu>0$. Write $\pi_m$ for the stationary law of the number of failed machines with
population $m$ and $Z_m=\sum_{j=0}^m m! (\lambda/\mu)^j/(m-j)!$. The stationary failure flux
from state $i\lt N$ is $F_i=(N-i)\lambda\pi_N(i)$. Its total $\Lambda=\sum_{i\lt N}F_i$ is positive,
and the probability $F_i/\Lambda$ seen just before a failure is $\pi_{N-1}(i)$. In particular,
$\Lambda=\lambda(N-\mathbb E_{\pi_N}X)=\mu(1-\pi_N(0))=N\lambda Z_{N-1}/Z_N$.

## Proof

Write $\rho=\lambda/\mu$. In the [finite-source queue](finite-birth-death-queues/finite-birth-death-queue.md), the number $X$ of failed machines moves from $n$ to $n+1$ at rate $(N-n)\lambda$ and, for $n\ge1$, to $n-1$ at rate $\mu$; its [stationary law](finite-birth-death-queues/stationary-law-of-finite-birth-death-queue.md) is

$$
\pi_N(n)=\frac{1}{Z_N}\,\frac{N!}{(N-n)!}\,\rho^{n}, \qquad 0\le n\le N,
$$

and for $N=0$, the system with no machines, $Z_0=1$ and $\pi_0=\delta_0$. Write $\Lambda_N$ for the total flux $\Lambda$ and $a_N(n)=F_n/\Lambda_N$ for the law seen just before a failure, $0\le n\le N-1$. The state $n=N$ is excluded because no machine is working there, so its failure flux is $0$. The total is positive: its $n=0$ term is $N\lambda\,\pi_N(0)>0$ because $N\ge 1$.

Fix $0\le n\le N-1$. The key identity is

$$
(N-n)\,\frac{N!}{(N-n)!}=\frac{N!}{(N-1-n)!}=N\cdot\frac{(N-1)!}{(N-1-n)!}.
$$

Multiply by $\lambda\rho^{n}/Z_N$:

$$
(N-n)\lambda\,\pi_N(n)=\frac{N\lambda}{Z_N}\cdot\frac{(N-1)!}{(N-1-n)!}\,\rho^{n}=\frac{N\lambda\,Z_{N-1}}{Z_N}\,\pi_{N-1}(n).
$$

Summing over $n=0,\dots,N-1$ and using $\sum_{n=0}^{N-1}\pi_{N-1}(n)=1$ gives $\Lambda_N=N\lambda Z_{N-1}/Z_N$, which is positive. Dividing the displayed identity by $\Lambda_N$ gives $a_N(n)=\pi_{N-1}(n)$.

For the other two expressions of $\Lambda_N$: since $(N-n)\pi_N(n)=0$ at $n=N$, we have $\Lambda_N=\lambda\sum_{n=0}^{N}(N-n)\pi_N(n)=\lambda(N-\mathbb{E}_{\pi_N}X)$. The detailed-balance relations from the stationary-law page are $(N-n)\lambda\,\pi_N(n)=\mu\,\pi_N(n+1)$ for $0\le n\le N-1$. Summing them gives $\Lambda_N=\mu\sum_{n=1}^{N}\pi_N(n)=\mu(1-\pi_N(0))$.

For $N=1$, the set $\{0,\dots,N-1\}$ is $\{0\}$, so $a_1(0)=1$, which is $\pi_0=\delta_0$. Separately, $\pi_1(1)=\rho/Z_1=\rho/(1+\rho)$. $\blacksquare$

## Remarks

- **Calendar time versus arrival sampling.** The distribution $\pi_N$ is the stationary calendar-time law. The law $a_N$ samples the state only at failure epochs, which happen more often when more machines are working. The two laws differ in general. For $N=1$, the arrival law is $a_1=\pi_0=\delta_0$: the single machine always fails into an empty repair facility. In calendar time, however, the facility is busy with probability $\pi_1(1)=\rho/(1+\rho)>0$.
- The number $\Lambda_N$ is the stationary failure rate, equal to the throughput.
- The proof uses only the birth factor $(N-n)$ of the product form. The repair rates enter $a_N$ and $\pi_{N-1}$ in the same way, so they cancel.
- Here the observation law is defined by stationary failure flux. The identity with the reduced population is the single-repairer instance of the closed-network arrival theorem of Sevcik and Mitrani; the factorial calculation above derives it directly.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling* (2017), [§7.7, Remark 7.13, (7.13)–(7.14), and §7.8, arrival theorem and Remark 7.14, pp. 60–62](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=60), for the repair model's equilibrium probabilities and the reduced-population sampling law. Boxma states the arrival theorem for closed product-form networks and gives the machine-repair equilibrium law; its single-repairer form and the three throughput expressions are not stated there and are proved here.
- S. S. Lavenberg and M. Reiser, *Stationary state probabilities at arrival instants for closed queueing networks with multiple types of customers*, [abstract, J. Appl. Probab. 17 (1980), 1048–1061](https://doi.org/10.2307/3213214), for the general arrival-epoch identity.
- M. Tribastone, [*Queueing Networks*, slide 20, “Arrival theorem”](https://www.pst.ifi.lmu.de/Lehre/fruhere-semester/sose-2012/perfmod/04-queueing-networks.pdf#page=20), states the arrival theorem in single-population notation. In this application a machine alternates between independent operation (a delay station) and the single repairer. The theorem is applied just before entry to repair; restricting the reduced network state to the repair station gives $\pi_{N-1}$. The factorial proof derives that marginal and its normalizing constant directly.
- K. C. Sevcik and I. Mitrani, [“The Distribution of Queuing Network States at Input and Output Instants”](https://doi.org/10.1145/322248.322257), *Journal of the ACM* 28 (1981), 358–371.
