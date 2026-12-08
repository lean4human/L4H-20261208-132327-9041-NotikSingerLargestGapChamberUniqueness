# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Notik’s conjecture on unique chamber minima for largest-gap Singer rulers

## Original statement

    Let $m$ be a prime power and $N=m^2+m+1$. Take a Singer perfect difference set $D\subseteq\mathbb{Z}/N\mathbb{Z}$ with $m+1$ elements and any multiplier $t$ with $\gcd(t,N)=1$. Cut the circle at any largest gap between consecutive residues of $tD$ in cyclic order, including the wraparound gap in the comparison. Starting just after the cut, read the marks in increasing cyclic order and translate the first mark to zero. Write $0=x_0<\cdots<x_m$ for the resulting integer ruler.
    
    For each label $p=(i,j)$ with $0\le i<j\le m$, write $d_x(p)=x_j-x_i$ and $d_y(p)=y_j-y_i$. The positive distances $d_x(p)$ are pairwise distinct. The chamber of $x$ consists of the real mark sequences $0=y_0<\cdots<y_m$ satisfying, for all labels $p,r$,
    $$
    d_y(p)\ge 1,\qquad d_x(p)<d_x(r)\ \Longrightarrow\ d_y(p)+1\le d_y(r).
    $$
    Is every such $x$ the unique shortest point of its chamber? Equivalently, does $x$ belong to its chamber, and must every point $y$ of that chamber with $y_m\le x_m$ satisfy $y_i=x_i$ for all $i$?

## Source or original work

    Esther Notik, Golomb rulers with real marks: the real and integer optima agree up to ten marks, arXiv:2611.22656v1 (2026), DOI 10.48550/arXiv.2611.22656. arXiv:2611.22656v1, §7, printed p. 7, paragraph headed Conjecture. The definition on p. 6 uses a largest-gap cut. The separate computation on p. 7 tests 116,868 cuts at other gaps for prime powers up to 47. It includes 396 rulers with a shorter chamber point and 18 rulers tied for shortest. Proposition 2 gives a shorter chamber point for a non-largest-gap cut.

## Definitions and assumptions

    Here a perfect difference set has exactly one ordered representation $b-a$ of each nonzero residue, with $a,b\in D$ and $a\ne b$. Every unit multiplier and every maximizing cut is allowed. If the omitted gap has size $G$, then $x_m+G=N$ and $x_{i+1}-x_i\le G$ for each $0\le i<m$. The first mark is fixed at zero, so the objective is the last mark.
