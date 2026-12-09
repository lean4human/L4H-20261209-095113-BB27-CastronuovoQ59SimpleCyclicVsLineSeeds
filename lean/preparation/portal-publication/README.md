# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Castronuovo–Dennunzio–Margara Question 5.9 on simple seeds on rings and on the infinite line

## Original statement

    Do there exist positive integers $n$ and $k$ and a Boolean local rule $\varphi\colon\{0,1\}^{n}\to\{0,1\}$ such that its lift to $k$-variable Boolean functions admits a complete simple seed on a finite ring of some length $N\ge n$, while every simple seed on the infinite line is incomplete for that same rule and input count?

## Source or original work

    Niccolò Castronuovo, Alberto Dennunzio, and Luciano Margara. Computing Functions Through the Orbits of Dynamical Systems: The Case of Cellular Automata. arXiv:2610.34096v1 (25 October 2026). DOI 10.48550/arXiv.2610.34096. §5, printed and PDF p. 24, Question 5.9, “Simple seeds: rings versus the infinite line”. See §§2.2–2.5 for the definitions and Proposition 2.14.

## Definitions and assumptions

    Let $\mathcal{B}_k$ be the set of all functions $\{0,1\}^{k}\to\{0,1\}$. Each initial seed symbol is either a constant function $0$ or $1$, or a coordinate projection. It is simple if every coordinate projection occurs at exactly one site. On $\mathbb{Z}$ the initial seed equals one of the two constant functions outside a finite set. On the ring $\mathbb{Z}/N\mathbb{Z}$ all positions are read modulo $N$.
    
    Each synchronous step at site $i$ reads the ordered offsets from $-\lfloor(n-1)/2\rfloor$ through $\lfloor n/2\rfloor$ and applies $\varphi$ pointwise in the Boolean input assignment. A seed is complete if every function in $\mathcal{B}_k$ occurs as the state of some site at some integer time $t\ge 0$.
