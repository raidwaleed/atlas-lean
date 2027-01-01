# Convex arcs with a given support triangle

Let $p_1, p_0, p_2 \in \mathbb{R}^2$ be points that are not collinear, and put $a = p_0 - p_1$ and $b = p_2 - p_0$. Let $x : [0, 1] \to \mathbb{R}^2$ be a curve of class $C^1$. It is called a **short convex arc with support triangle** $p_1 p_0 p_2$ when $x(0) = p_1$, $x(1) = p_2$ and

- $\dot x(0)$ is a positive multiple of $a$ and $\dot x(1)$ is a positive multiple of $b$;
- for every $t$, $\dot x(t) = \alpha a + \beta b$ with $\alpha, \beta \ge 0$ that are not both $0$;
- with these $\alpha$ and $\beta$, the quotient $\beta/(\alpha + \beta)$ does not decrease along the arc.

So the arc leads from $p_1$ to $p_2$, and its tangent lines at $p_1$ and $p_2$ meet at $p_0$. For a curve of class $C^2$ that satisfies the first two conditions, the third one says that $\det(\dot x(t), \ddot x(t))$ is $0$ or has the sign of $\det(a, b)$ for every $t$, since the derivative of the quotient is $\det(\dot x, \ddot x)/\bigl(\det(a, b)(\alpha + \beta)^2\bigr)$.

The **affine distance** of the pair of line elements $(p_1, p_1p_0)$ and $(p_2, p_0p_2)$ is

$$d(p_1, p_2) = 2\, A(p_1, p_2)^{1/3},$$

where $A(p_1, p_2)$ is the area of the support triangle $p_1 p_0 p_2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Compare the three conditions above with the notion of a short convex arc in the source.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Theorems 2 and 3 and the Lemma of Sect. 5.1, after Blaschke.
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).

The three conditions on the curve are chosen here: they fix the end tangents, keep the motion regular and inside the cone spanned by $a$ and $b$, and make the curve turn in one direction only.
