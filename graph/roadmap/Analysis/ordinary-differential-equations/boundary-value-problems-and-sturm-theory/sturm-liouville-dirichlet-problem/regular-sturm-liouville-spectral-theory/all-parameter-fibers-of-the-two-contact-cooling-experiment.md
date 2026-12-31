# All parameter fibers of the two-contact cooling experiment

A homogeneous rod has known length $L>0$, unit volumetric heat capacity, unknown diffusivity $\kappa>0$ and unknown finite end conductances $a,b\ge0$ to surroundings at temperature zero. The model is

$$
u_t=\kappa u_{xx},\qquad \kappa u_x(0,t)=a u(0,t),\qquad -\kappa u_x(L,t)=b u(L,t).
$$

Start the heat semigroup for these separated boundary conditions at the constant one in $L^2(0,L)$. No compatibility at the initial corners is required. The only observation is the unnormalized total heat

$$
H(t)=\int_0^L u(x,t)\,dx\qquad(t>0)
$$

in known time units. A fiber consists of all triples $(\kappa,a,b)$ giving the same function $H$ at every positive time. Reversing the rod always preserves the record. Up to that reversal, the complete list of fibers is as follows:

1. If $a,b$ are positive and unequal, the record determines $\kappa$ and the unordered pair of conductances uniquely.
2. The record is identically $L$ if and only if $a=b=0$. Its fiber contains every positive diffusivity with those insulated ends.
3. For each $h>0$ and $\kappa>0$, the two triples $(\kappa,h,0)$ and $(\kappa/4,h/2,h/2)$ give identical records and together form one entire fiber.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the spatial operator $-\kappa\,d^2/dx^2$, with a Neumann condition at each insulated end.
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [High-frequency cooling data as a two-atom moment problem](high-frequency-cooling-data-as-a-two-atom-moment-problem.md)
- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md)
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Expansion

- Separate the possibilities of zero, one and two distinct atoms in the measure determined by the record.
- For the one-atom case, compare the full evolutions by folding each mode of the rod with one insulated end onto two half intervals. Check the derivatives at the midpoint and the contribution of the remaining modes to the total heat.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.1.1, (6.1.1), (6.1.3)–(6.1.5), printed p. 209 (not read; unverified), for the interval heat equation, initial data and separated time factor; §6.1.3(b),(e) and §6.1.4, printed p. 212 (not read; unverified), for the Neumann and Robin alternatives and the constant Neumann mode.
- The classification of the fibers is derived here.
