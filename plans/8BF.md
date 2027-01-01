# 8BF implementation notes · Bargaining with an uncertain disagreement point

Follow `[Thoms94]` §5.2, Theorem 12. The chapter gives no proof and refers to two papers of Chun and Thomson. The proof here is our own.

1. **One feasible set.** In [Directional.lean](../GameTheoryLib/Coalitional/Bargaining/Directional.lean), the set of feasible payoffs is fixed, and only the disagreement point moves. All axioms of the theorem except continuity are about one fixed set. So the theorem is about one set, too, and the direction can depend on the set.
2. **A separate definition of feasible sets.** The sets in `BargainingGame` are compact. Here the players can give up any amount, so the sets are not bounded below.
3. **A point with one normal vector.** The boundary can have corners. We take the largest ball around an interior point. Where it touches the boundary, all directions into a half space lead into the set. One such point is enough.
4. **No derivatives.** The bounds on the gains are suprema of quotients. Concavity shows that these quotients do not decrease on the way to the boundary.
5. **The ray behind the disagreement point.** If the disagreement point moves away from the agreement, then the agreement does not change. This compares any disagreement point with the point of step 3.

**Compared with the source.**

- We assume that giving up payoffs leads to an interior point. So no part of the boundary is parallel to an axis. The source does not assume this.
- The source assumes that the solution is continuous. We do not need this.

EconCSLib and LeanInfoTheory are not used here.

Not covered: sets with a boundary parallel to an axis, where continuity in the set is needed, and weak disagreement point concavity (Theorem 13).
