# The BSR separation-logic translation of a universal sentence with two unary functions

Let $k\ge2$ and let $\psi=\forall x\,\varphi$ be a first-order sentence, where $\varphi$ is quantifier-free and built with equality from the variable $x$ and two unary function symbols $f,g$. Let $t_1,\dots,t_r$ be the terms that occur in $\varphi$ other than $x$, each term listed after its argument, and put $t_0=x$. Take fresh variables $x_0$, $y_{t_i}$ ($1\le i\le r$), $y,z,v_3,\dots,v_k$ and $w_{i,j}$ ($1\le i\le r$, $1\le j\le k$), pairwise distinct and distinct from $x$, and put $y_{t_0}=x$. For $t_i=f(t_l)$ and $t_i=g(t_l)$ let, respectively,

$$
C_i=(y_{t_l}\mapsto(y_{t_i},w_{i,2},\dots,w_{i,k}))*\top,\qquad C_i=(y_{t_l}\mapsto(w_{i,1},y_{t_i},w_{i,3},\dots,w_{i,k}))*\top,
$$

and let $\varphi'$ be $\varphi$ with every term $t_i$ replaced by $y_{t_i}$. Write $\bar v=(v_3,\dots,v_k)$, $\bar y=(y_{t_1},\dots,y_{t_r})$, and let $\bar w$ be the list of the variables $w_{i,j}$ that occur in $C_1,\dots,C_r$, ordered by $i$ and then by $j$. For $k=2$ the tuple $\bar v$ is empty, the cell of $x$ is $x\mapsto(y,z)$, and the records in $C_i$ are $(y_{t_i},w_{i,2})$ and $(w_{i,1},y_{t_i})$. For $r=0$ the tuples $\bar y$ and $\bar w$ are empty and the conjunction of the $C_i$ is $\top$. A quantifier over an empty tuple is left out. With $\mathsf{dom}$ as on the page on [domain and cell formulas](heap-domain-and-cell-formulas.md), the translation $\tau(\psi)$ is the sentence

$$
\exists x_0\,\forall x\,\forall y\,\forall z\,\forall\bar v\,\forall\bar y\,\forall\bar w\;\Bigl(\mathsf{dom}(x_0)\wedge\bigl((x\mapsto(y,z,v_3,\dots,v_k))*\top\to\mathsf{dom}(y)\wedge\mathsf{dom}(z)\bigr)\wedge\Bigl(\mathsf{dom}(x)\wedge\bigwedge_{i=1}^rC_i\to\varphi'\Bigr)\Bigr)
$$

of the Bernays–Schönfinkel–Ramsey fragment of separation logic with $k$ record fields. It is computed from $\psi$ by a recursion on the syntax tree of $\varphi$.

## Depends on

- [Separation-logic formulas for the domain of a heap and the value of a cell](heap-domain-and-cell-formulas.md), for $\mathsf{dom}$

## Proof depends on

None.

## Expansion

Compare the sentence with the reduction of Echenim, Iosif and Peltier that the page on [the translation](bsr-separation-logic-encodes-two-unary-functions.md) cites.

## Sources

The sentence in this form is defined here.
