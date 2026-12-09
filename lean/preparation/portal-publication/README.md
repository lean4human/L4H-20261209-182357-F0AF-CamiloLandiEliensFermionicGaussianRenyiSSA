# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strong subadditivity of fermionic Gaussian Rényi entropy for 0 ≤ α ≤ 1

## Original statement

    For a physical fermionic Gaussian covariance \(\Gamma\) and a set of modes \(X\), let \(\Gamma_X\) be the principal submatrix retaining both Majorana coordinates of each mode in \(X\). Define
    \[
    p_t=\frac{1+t}{2},\qquad q_t=\frac{1-t}{2},\qquad
    S_\alpha(\Gamma_X)=\frac12\sum_{t\in\operatorname{spec}(i\Gamma_X)} h_\alpha(t).
    \]
    Use the following binary entropy for \(t\in[-1,1]\), with \(0\log 0=0\).
    \[
    h_\alpha(t)=
    \begin{cases}
    \log 2 & \alpha=0,\ |t|<1,\\
    0 & \alpha=0,\ |t|=1,\\
    -(p_t\log p_t+q_t\log q_t) & \alpha=1,\\
    \dfrac{\log(p_t^\alpha+q_t^\alpha)}{1-\alpha} & 0<\alpha<1.
    \end{cases}
    \]
    Count eigenvalues with multiplicity and set \(S_\alpha(\Gamma_\varnothing)=0\). Does the following inequality hold for every finite number \(n\) of modes, every physical covariance \(\Gamma\), every three pairwise disjoint sets of modes \(A,B,C\), and every real \(0\le\alpha\le1\)?
    \[
    S_\alpha(\Gamma_{A\cup B})+S_\alpha(\Gamma_{B\cup C})
    \ge S_\alpha(\Gamma_{A\cup B\cup C})+S_\alpha(\Gamma_B).
    \]

## Source or original work

    Camilo, Landi and Eliëns, arXiv:1810.07070v2, § IV.B, p. 6.

## Definitions and assumptions

    For \(n\ge0\) modes, \(\Gamma\) is a real \(2n\times 2n\) matrix with \(\Gamma^{\mathsf T}=-\Gamma\) and \(I-i\Gamma\succeq0\), where \(I\) is the identity and the order is the Hermitian positive semidefinite order. Thus \(i\Gamma\) and its principal submatrices are Hermitian with spectrum in \([-1,1]\). The mode sets may be empty. Pure states and modes with \(|t|=1\) are allowed.
