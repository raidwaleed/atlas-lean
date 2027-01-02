# Eshelby tensor in principal axes and elliptic integrals

Let $a_1,a_2,a_3>0$, let $\Omega=\{x\in\mathbb{R}^3:\sum_ix_i^2/a_i^2<1\}$ be the ellipsoid with these semi-axes, whose principal axes are the coordinate axes, and let $\lambda,\mu$ be Lamé parameters with $\mu>0$ and $3\lambda+2\mu>0$ and Poisson's ratio $\nu=\lambda/(2(\lambda+\mu))$. Let $S=S(\nu,a)$ be the Eshelby tensor of item 1 of [Eshelby's ellipsoidal inclusion theorem](eshelby-ellipsoidal-inclusion-theorem.md), taken symmetric in its last two indices: if the eigenstrain is a constant symmetric matrix $\varepsilon^*$ in $\Omega$ and zero outside $\Omega$, and the whole space has the stiffness with these Lamé parameters, then every weak solution in the sense of that page whose gradient tends to $0$ at infinity has the constant strain $S:\varepsilon^*$ in $\Omega$.

Mavko, Mukerji and Dvorkin (2009, §2.9, pp. 56–68), crediting Eshelby (1957), present the components $S_{ijkl}$ in these principal axes through elliptic integrals. They depend only on $\nu$ and the ratios $a_1:a_2:a_3$.

## Depends on

- [Eshelby's ellipsoidal inclusion theorem](eshelby-ellipsoidal-inclusion-theorem.md), for the Eshelby tensor

## Proof depends on

None.

## Expansion

- Source check: write out the components and the elliptic integrals from the places cited below, for three different semi-axes and for the cases with equal semi-axes, and compare the case $a_1=a_2=a_3$ with item 2 of the theorem.

## Sources

- J. D. Eshelby, The determination of the elastic field of an ellipsoidal inclusion, and related problems, *Proceedings of the Royal Society of London A* 241 (1957), pp. 376–396, [DOI:10.1098/rspa.1957.0133](https://doi.org/10.1098/rspa.1957.0133), credited for the Eshelby tensor, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68, for the components of the Eshelby tensor (not read; unverified).
