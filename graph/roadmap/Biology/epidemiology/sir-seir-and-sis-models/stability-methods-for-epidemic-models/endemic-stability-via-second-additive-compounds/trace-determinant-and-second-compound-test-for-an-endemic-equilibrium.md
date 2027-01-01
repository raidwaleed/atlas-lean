# Trace, determinant and second-compound test for an endemic equilibrium

**Second additive compound.** For a real $3 \times 3$ matrix $M = (m_{ij})$,

$$M^{[2]} = \begin{pmatrix} m_{11} + m_{22} & m_{23} & -m_{13} \\ m_{32} & m_{11} + m_{33} & m_{12} \\ -m_{31} & m_{21} & m_{22} + m_{33} \end{pmatrix}.$$

**Lemma.** Every complex eigenvalue of $M$ has negative real part if and only if $\operatorname{tr} M < 0$, $\det M < 0$ and $\det M^{[2]} < 0$.

## Proof sketch

For a $3 \times 3$ matrix with eigenvalues $\lambda_1, \lambda_2, \lambda_3$, $\det M = \lambda_1 \lambda_2 \lambda_3$, $\operatorname{tr} M = \sum \lambda_i$ and $\det M^{[2]} = \prod_{i<j} (\lambda_i + \lambda_j)$. If all three eigenvalues are real, $\det M < 0$ forces an odd number of negative ones; with $\operatorname{tr} M < 0$ and $\det M^{[2]} < 0$ the case of one negative and two positive eigenvalues is excluded. If $\lambda_{2,3} = \alpha \pm i\omega$, then $\det M^{[2]} = 2\alpha\,|\lambda_1 + \lambda_2|^2$, so $\det M^{[2]} < 0$ gives $\alpha < 0$ and $\det M < 0$ then gives $\lambda_1 < 0$. In the geometric approach (Li–Muldowney) the same compound matrix, evaluated along trajectories, can yield Bendixson-type criteria that, under additional hypotheses, exclude periodic orbits and give global stability of the endemic equilibrium.

## Remarks

The source's claims beyond the statement above. The Lean theorem `Matrix.exists_roots_secondAdditiveCompound` gives the following in the complex specialization: if $\lambda_1, \lambda_2, \lambda_3$ are the eigenvalues of $M$, with algebraic multiplicity, those of $M^{[2]}$ are $\lambda_2 + \lambda_3$, $\lambda_1 + \lambda_3$ and $\lambda_1 + \lambda_2$.

## Related results

- [SEIQR model with non-monotone incidence: threshold and endemic stability](seiqr-model-with-non-monotone-incidence-threshold-and-endemic-stability.md), an application to the $3\times3$ block of an epidemic Jacobian

## Sources

- A. Khan, R. Zarin, G. Hussain, N. A. Ahmad, M. H. Mohd, A. Yusuf, "Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)", Results in Physics (2021), Lemma 1 (local stability via trace, determinant and second compound). <https://doi.org/10.1016/j.rinp.2020.103703> (PMC7834202).
