# TE and TM modes of a rectangular PEC waveguide and nonexistence of TEM modes

In a lossless homogeneous PEC rectangular waveguide $[0,a]\times[0,b]$, every source-free time-harmonic field with a given propagation constant (a *solution* in the sense below) is a finite superposition of $\mathrm{TE}_{mn}$ and $\mathrm{TM}_{mn}$ modes with cutoff wavenumbers $k_{c,mn}^2 = (m\pi/a)^2 + (n\pi/b)^2$. The first part below is about TEM fields in guides with a simply connected cross-section.

**Theorem.** Let $a, b > 0$, permittivity $\varepsilon > 0$, permeability $\mu > 0$, phase speed $v = (\varepsilon\mu)^{-1/2}$, and angular frequency $\omega > 0$. Consider time-harmonic waveguide fields with $z, t$-dependence $e^{i(\beta z - \omega t)}$, $\beta\in\mathbb{C}$, inside the hollow perfectly conducting (PEC) waveguide $D\times\mathbb{R}$. A *solution* is a pair of complex amplitudes $\mathbf{E}, \mathbf{H}$ on the cross-section, continuously differentiable in $D$ and continuous on $\overline{D}$, that satisfies the source-free Maxwell equations $\nabla\times\mathbf{E} = i\omega\mu\mathbf{H}$, $\nabla\times\mathbf{H} = -i\omega\varepsilon\mathbf{E}$, $\nabla\cdot\mathbf{E} = \nabla\cdot\mathbf{H} = 0$ in $D$, with $\partial_z$ replaced by $i\beta$, and has vanishing tangential $\mathbf{E}$ and normal $\mathbf{H}$ on $\partial D$, at a corner for both adjacent faces.

**1. Nonexistence of hollow-guide TEM modes.** Let $D \subset \mathbb{R}^2$ be a bounded simply connected Lipschitz domain whose boundary is a finite union of $C^1$ arcs. Then $\partial D$ is connected. If a solution with $\beta = \omega/v$ has $E_z \equiv 0$ and $H_z \equiv 0$, then its transverse electric field satisfies $\nabla_\perp\times\mathbf{E}_\perp = \mathbf{0}$ and $\nabla_\perp\cdot\mathbf{E}_\perp = 0$ on $D$, and $\mathbf{E}_\perp = -\nabla_\perp\phi$ for a potential $\phi$ that is harmonic in $D$, continuous on $\overline{D}$ and constant on $\partial D$. This $\phi$ is constant on $\overline{D}$, and $\mathbf{E}_\perp \equiv \mathbf{0}$, $\mathbf{H}_\perp \equiv \mathbf{0}$ in $D$.

**2. Rectangular $\mathrm{TE}_{mn}$ and $\mathrm{TM}_{mn}$ modes.** Let $D = (0, a)\times(0, b)$, let $m, n$ be integers, and let $E_0, H_0$ be nonzero complex amplitudes. The modes have the following axial components $\psi$, which are not identically zero and solve the transverse Helmholtz equation $(\nabla_\perp^2 + k_c^2)\psi = 0$ with $k_c = k_{c,mn}$ below:

- **$\mathrm{TM}_{mn}$ modes ($H_z \equiv 0$, $m \ge 1, n \ge 1$):** $E_z(x, y) = E_0 \sin(m\pi x/a)\sin(n\pi y/b)$ (Dirichlet boundary condition on $\partial D$);
- **$\mathrm{TE}_{mn}$ modes ($E_z \equiv 0$, $m, n \ge 0$, $(m, n) \ne (0, 0)$):** $H_z(x, y) = H_0 \cos(m\pi x/a)\cos(n\pi y/b)$ (Neumann boundary condition on $\partial D$).

The transverse components of a mode are

$$
\mathbf{E}_\perp = \frac{i}{k_c^2}\big(\beta\,\nabla_\perp E_z + \omega\mu\, J\nabla_\perp H_z\big), \qquad \mathbf{H}_\perp = \frac{i}{k_c^2}\big(\beta\,\nabla_\perp H_z - \omega\varepsilon\, J\nabla_\perp E_z\big), \qquad J(x, y) = (y, -x).
$$

In both families the cutoff wavenumber is $k_{c,mn} > 0$, and a mode is a solution for a given $\beta \in \mathbb{C}$ exactly when $\beta$ obeys the second equation in

$$
k_{c,mn}^2 = \left(\frac{m\pi}{a}\right)^2 + \left(\frac{n\pi}{b}\right)^2, \qquad \beta^2 = \omega^2\varepsilon\mu - k_{c,mn}^2.
$$

Such a complex $\beta$ always exists, and a real $\beta > 0$ exists iff $\omega > \omega_{c,mn} := v\,k_{c,mn}$. For every $\beta \in \mathbb{C}$, every solution in the rectangular guide is, in $D$, a finite sum of $\mathrm{TE}_{mn}$ and $\mathrm{TM}_{mn}$ modes that obey the second equation with this $\beta$; the empty sum is the zero field. When $a > b$, the $\mathrm{TE}_{10}$ mode has the cutoff $\omega_{c,10} = \pi v / a$, and every other mode of the two families has a strictly larger one.

## Remarks

The source's claims beyond the statement above. No nonzero TEM field exists in a guide of part 1, in either direction of propagation. This is derived here: for $E_z\equiv H_z\equiv0$ the transverse curl equations give $\beta^2=\omega^2\varepsilon\mu$ unless the field vanishes, so $\beta=\pm\omega/v$; and if $(\mathbf E_\perp,\mathbf H_\perp)$ is a solution for $\beta=-\omega/v$, then $(\mathbf E_\perp,-\mathbf H_\perp)$ is one for $\beta=\omega/v$, which vanishes by part 1.

Part 2 generalizes the single $\mathrm{TE}_{10}$ waveguide mode to the full rectangular TE/TM modal spectrum; for this mode and real $\beta$, the equation $\beta^2 = \omega^2\varepsilon\mu - k_{c,mn}^2$ of part 2 is the [TE10 dispersion relation](../electromagnetic-fields-and-waves/te10-mode-of-a-rectangular-waveguide/te10-dispersion.md) with $c_0 = v$. Part 1 is the topological obstruction against TEM propagation in hollow single-conductor guides: the cross-section is simply connected, so its boundary is connected, and as the tangential electric field vanishes there, the potential is constant on it. This is not part of the formal statement.

## Proof sketch

Write the curl equations in transverse and longitudinal components to express $\mathbf{E}_\perp, \mathbf{H}_\perp$ in terms of $\nabla_\perp E_z$ and $\nabla_\perp H_z$ whenever $k_c^2 = \omega^2\varepsilon\mu - \beta^2 \ne 0$. In part 1, where $E_z \equiv 0$, $H_z \equiv 0$ and $\beta = \omega/v$, one has $\mathbf{E}_\perp = -\nabla_\perp\phi$ with $\Delta_\perp\phi = 0$ and $\phi|_{\partial D} = \text{const}$; this forces $\mathbf{E}_\perp = \mathbf{0}$ on simply connected $D$, by the maximum principle. On $(0,a)\times(0,b)$, the Dirichlet and Neumann Laplacian eigenfunctions yield $\mathrm{TM}_{mn}$ and $\mathrm{TE}_{mn}$ directly.

The proof uses [TE10 dispersion relation](../electromagnetic-fields-and-waves/te10-mode-of-a-rectangular-waveguide/te10-dispersion.md) and [The electric field vanishes in an empty cavity of a conductor](../electrostatics/field-in-an-empty-cavity-of-a-conductor.md).

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Chapter 8, Sections 8.2–8.4, pp. 356–365.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II (Basic Books, 2010), Chapter 24, [official online edition](https://www.feynmanlectures.caltech.edu/II_24.html).
