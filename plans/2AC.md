# 2AC implementation notes · Which channel to use

Follow `[LT11]`, §9.3.1 and §9.3.2.1 (pages 258–259).

1. The source looks at two users with three channels, and at three users with two channels. In
   [ChannelChoice.lean](../GameTheoryLib/Examples/NormalForm/ChannelChoice.lean), the numbers of users and channels are arbitrary.
2. A user is successful if nobody else chooses the same channel. The expected payoff is the formula (9.35) for three users and two channels.
3. The test for pure equilibria, the best sum of payoffs, and the uniqueness of the equilibrium in which all users choose all channels are our own
   versions for the general case. The source states the results for its two examples without proofs.
4. In [TwoChannels.lean](../GameTheoryLib/Examples/NormalForm/TwoChannels.lean), find all mixed equilibria for two channels and any number of users. For
   three users, this gives the list of the source and the set of payoffs (9.36).
5. The end of §9.3.2.3 has two statements about the repeated game with a public signal that do not agree. By (9.52), the limit of the payoffs is the
   convex hull of the set (9.36). By the last sentence of the section, the limit is the set $V$ of (9.39). But $V$ contains the point zero, and the convex
   hull does not, because all its points satisfy (9.44). We did not study the repeated game here.

Not covered: the repeated games (§§9.3.2.2 and 9.3.2.3), the spatial model (§9.3.3), and channels of different quality.
