# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Davila’s claw-free zombie damage conjecture

## Original statement

    For every finite, nonempty, connected, claw-free simple graph $G$, Davila conjectured
    $$
    \operatorname{zdmg}(G)\le 4\,\operatorname{dmg}(G).
    $$
    Here $\operatorname{dmg}(G)$ is the ordinary one-cop damage number and $\operatorname{zdmg}(G)$ is the one-zombie damage number.

## Source or original work

    Randy Davila, *The Zombie Damage Number of a Graph*, arXiv:2607.16382v1 (17 July 2026), §7, Conjecture 22 (Theo-Conjecture). The graph conventions and game definitions appear in §2, including Definition 1.

## Definitions and assumptions

    Claw-free means that $G$ has no induced $K_{1,3}$. Equivalently, no vertex has three distinct pairwise nonadjacent neighbors. The quantifier includes graphs of damage zero and the one-vertex graph.
    
    Both games have one pursuer, one evader, and perfect information. The pursuer chooses a starting vertex first, and the evader chooses a starting vertex after seeing it. Both players can use the full history. The evader is the robber in the ordinary game and the survivor in the zombie game. In each round the pursuer moves first. If that move ends at the evader’s vertex, capture ends the game before the evader’s turn. In the ordinary game the cop can move to a neighbor or pass. In the zombie game, at distinct vertices $z$ and $s$, the zombie must move to a neighbor $z'$ with $d_G(z',s)=d_G(z,s)-1$ and may choose any such neighbor. In either game the evader can move to a neighbor or pass. Coincident starting vertices allow capture before any damage.
    
    A vertex is damaged when the evader survives the pursuer’s move and completes a legal move from that vertex, with a pass counting as a move. The score is the number of distinct damaged vertices over the whole play, including infinite play. Each damage number is the least $k$ for which some legal pursuer strategy guarantees score at most $k$ against every legal evader strategy.
