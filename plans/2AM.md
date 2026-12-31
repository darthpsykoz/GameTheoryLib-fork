# 2AM implementation notes · Repeated water-filling with one receiver

Follow `[LT11]`, §8.2.1.1 (pages 213–214). There the users have several antennas and take turns in a fixed order. The book says that they converge to an
equilibrium, and that Yu and others (2004) prove this. We did not read this paper. We only treat parallel channels, as in [2K](2K.md), and the
proof is our own.

1. In [BestResponsePlay.lean](../GameTheoryLib/NormalForm/Potential/BestResponsePlay.lean), one player after the other changes to a best response. In every
   `B` steps, each player has a turn. The order can be different each time.
2. The potential increases and is bounded, so it converges. Let `σ` be a limit of the play along an ultrafilter. On this ultrafilter, the player in turn is
   always the same one, since there are finitely many players. After the turn, the play has a limit with the same potential. So the old and
   the new action of this player are best responses at `σ`. They are equal, because best responses are unique. So the limit does not change.
3. After `B` steps, each player had a turn close to `σ`. So `σ` is an equilibrium.
4. Every continuous function with the same value at all equilibria converges to this value along the play.
5. In [PowerAllocationPlay.lean](../GameTheoryLib/Examples/NormalForm/PowerAllocationPlay.lean), an equilibrium is the same as a maximum of the sum rate
   (2K). Here the receiver decodes the users one after the other. So this is not the sum of the payoffs, where each user treats the others as noise.
   Page 214 makes the same distinction. The logarithm is strictly concave, so two maxima have the same received power on each channel.

We do not prove that the powers of the single users converge. We prove that their limits are equilibria, and that the sum rate and the received powers
converge. If there is only one equilibrium, then the powers converge to it (`IsTurnPlay.tendsto_of_unique`). By [2AN](2AN.md), this is the case for almost all gains.

Several antennas follow in [2AX](2AX.md). Not covered: users who change at the same time.
