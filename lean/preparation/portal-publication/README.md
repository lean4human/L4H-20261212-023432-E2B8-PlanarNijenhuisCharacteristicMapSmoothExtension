# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Smooth extension at rank-one points of planar Nijenhuis characteristic maps

## Original statement

    Describe all such smooth function germs at $p$ for which the quotient
    $$
    Q(x,y)=\frac{f(x,y)-f_x(x,y)\bigl(x+f_x(x,y)\bigr)}{f_y(x,y)},\qquad (x,y)\in D,
    $$
    has a smooth extension to an open neighborhood $V\subseteq U$ of $p$. The extension must agree with $Q$ on $V\cap D$.
    
    The Lean formulation asks for both directions of the following criterion in terms of $Q$ on $D$. For each finite word $\alpha$ of coordinate directions in $\{x,y\}$, let $D_\alpha Q$ be the iterated partial derivative, with the empty word giving $Q$. There must be one radius $r>0$ with $B(p,r)\subseteq U$ such that for each $\alpha$ there exists a constant $C_\alpha\ge0$ satisfying
    $$
    \begin{gathered}
    |D_\alpha Q(z)|\le C_\alpha,\\
    \left|\begin{aligned}
    &D_\alpha Q(w)-D_\alpha Q(z)\\
    &-\partial_x D_\alpha Q(z)(w_x-z_x)\\
    &-\partial_y D_\alpha Q(z)(w_y-z_y)
    \end{aligned}\right|\le C_\alpha\|w-z\|_\infty^2.
    \end{gathered}
    $$
    for all $z,w\in B(p,r)\cap D$. Here the ball and norm use the maximum of the absolute coordinate values. Show that these estimates are necessary and sufficient for the extension.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev, Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry, arXiv preprint, 2026. Section Twelve, Problem Seventy-Two, page seventy.

## Definitions and assumptions

    Let $U\subseteq\mathbb R^2$ be open, let $p\in U$, and let $f\colon U\to\mathbb R$ be smooth. Assume $f_y(p)=0$ and that $D=\{z\in U:f_y(z)\ne0\}$ is dense in $U$. The set $D$ is open by smoothness. In the coordinates of the question the characteristic map is $\Phi(x,y)=(x,f(x,y))$. Its differential has rank one at $p$.
