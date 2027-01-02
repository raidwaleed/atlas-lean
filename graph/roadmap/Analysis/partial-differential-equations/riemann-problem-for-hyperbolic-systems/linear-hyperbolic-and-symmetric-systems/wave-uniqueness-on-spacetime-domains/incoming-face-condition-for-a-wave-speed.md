# Incoming face condition for a wave speed

Let $c>0$ be a real number, called the wave speed, and let $n\ge1$ be an integer. Let $\nu=(\nu_t,\nu_x)\in\mathbb R\times\mathbb R^n$ be a unit vector, with time first and space second: $\nu_t^2+\|\nu_x\|^2=1$, where $\|\cdot\|$ is the Euclidean norm on $\mathbb R^n$. The vector $\nu$ is said to satisfy the incoming face condition for the speed $c$ when

$$
c\|\nu_x\|\le-\nu_t.
$$

See [Outgoing face condition for a wave speed](outgoing-face-condition-for-a-wave-speed.md) for the opposite sign of $\nu_t$, and [Incoming or outgoing face conditions at spacelike and characteristic boundary points](face-conditions-at-spacelike-and-characteristic-points.md) for the types of the points whose unit normal satisfies one of the two conditions.

## Remarks

The condition is applied to the outward unit normal $\nu$ at a regular boundary point of a domain in $\mathbb R_t\times\mathbb R_x^n$. Equality is allowed, so characteristic points can satisfy it. The condition gives $\nu_t < 0$, since $\nu$ is not the zero vector. This is not part of the definition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=300), University of Toronto APM346, snapshot of 7 June 2021, §9.2.3, boundary conditions on the normals preceding (9.2.5), p. 290.
