# Existence and uniqueness of the homogeneous hard-margin SVM solution for data separable through the origin

Let $d,m\ge 1$ be integers and let $((x_i,y_i))_{i=1}^m$ be a sample in $\mathbb R^d\times\{-1,1\}$, with signed feature vectors $z_i=y_ix_i$ and the Euclidean inner product and norm. Assume complete linear separability: some $v\in\mathbb R^d$ satisfies $\langle v,z_i\rangle>0$ for every $i$.

Then the [homogeneous hard-margin SVM program](hard-margin-svm-programs.md) has exactly one solution: there is exactly one $w\in\mathbb R^d$ with $\langle w,z_i\rangle\ge 1$ for every $i$ that minimizes $\|w\|_2^2$ among all such vectors.

## Depends on

- [Homogeneous hard-margin SVM program](hard-margin-svm-programs.md)
- [Signed Vec](../../implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/signed-vec.md)
- [Is Completely Separable](../../implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/is-completely-separable.md)

## Proof depends on

- [Existence and uniqueness of the nearest point](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md), applied to the feasible set and the point $0$

## Expansion

The statement is derived here. A good expansion compares it with a published treatment of the hard-margin program, with an exact locator.

## Proof sketch

Let $\mu=\min_i\langle v,z_i\rangle>0$. Then $v/\mu$ satisfies all constraints, so the feasible set is nonempty; it is closed and convex, as a finite intersection of closed half-spaces. The solutions are the points of this set nearest to $0$, and there is exactly one.

## Sources

The statement and its proof are derived here.

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014, §15.1, (15.2)–(15.3), for the program (not read; unverified).
