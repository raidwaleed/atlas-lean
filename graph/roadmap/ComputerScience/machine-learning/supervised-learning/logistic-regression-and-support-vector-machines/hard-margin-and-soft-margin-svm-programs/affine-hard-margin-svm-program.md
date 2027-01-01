# Affine hard-margin SVM program

Let $d,m\ge 1$ be integers and let $S=((x_i,y_i))_{i=1}^m$ be a sample in $\mathbb R^d\times\{-1,1\}$. Use the Euclidean inner product and norm. The affine hard-margin support vector machine (SVM) program is

$$
\min_{w\in\mathbb R^d,\ b\in\mathbb R}\|w\|_2^2
\quad\text{subject to}\quad y_i(\langle w,x_i\rangle+b)\ge 1
\quad (1\le i\le m).
$$

An *affine hard-margin SVM solution* is a pair $(w,b)$ that satisfies the $m$ constraints and whose value $\|w\|_2^2$ is at most that of every pair satisfying them. The offset $b$ is not penalized.

See [Homogeneous hard-margin SVM program](hard-margin-svm-programs.md) for the program without an offset.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §§15.1 and 15.1.1, (15.2) and (15.3), pp. 204–205; §26.3, (26.19), p. 384. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
