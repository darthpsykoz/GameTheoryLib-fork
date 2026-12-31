# LaV06 · Errata and proof notes

These are GameTheoryLib's working notes on LaValle, *Planning Algorithms* (Cambridge University Press, 2006). The library only uses §§9.3.2 and 9.3.3, on zero-sum games. For these
notes, §9.3.2 to Example 9.21 in §9.4.2 were read. Page numbers follow the free PDF of the book with two pages on each sheet, so they differ from the printed book. The author has a
[list of corrections](https://lavalle.pl/planning/errata.pdf) for the first printing. None of the entries below is in it. The results that the library uses stand. The entries are checked by hand and are not in Lean.

| Finding | Book | Status |
|---|---|---|
| [Several saddle points](#several-saddle-points) | §9.3.2, after Example 9.14, p. 463 | False, smaller number possible |
| [An equilibrium for three players](#an-equilibrium-for-three-players) | Example 9.21, §9.4.2, p. 476 | One of the two equilibria is wrong |
| [Linear programming](#linear-programming) | §9.3.3, end of Example 9.16, p. 468 | False |
| [Smaller points](#smaller-points) | pp. 467, 472 and 474 | Misprints, no effect on the results |

## Several saddle points

The text says that a matrix with more than one saddle point has at least four. This is only true if two of them are in different rows and in different columns. Let
Player 1 choose a row to make the cost small, and let the rows be $(0,0)$ and $(1,1)$. Then the two entries of the first row are saddle points, and there are no others.

## An equilibrium for three players

The example says that two profiles are equilibria, with the costs $(2,-4,2)$ and $(3,-2,-1)$. The second one is the profile $(2,1,1)$. There, Player 1 pays $3$. With the first action, Player 1
pays $L_1(1,1,1)=1$. So this is not an equilibrium. The profile $(1,2,1)$ with the costs $(2,-4,2)$ is the only equilibrium in pure strategies. The conclusion that
the players need to agree on one of two equilibria has no example here. Example 9.18 is an example with two players.

## Linear programming

The text says that all known algorithms for linear programs need a time that is at least exponential in the dimension. But there are algorithms whose time is polynomial in the size
of the input, such as the ellipsoid method (Khachiyan, 1979) and the interior point method (Karmarkar, 1984). So a game with 100 actions for each player is easy to solve.

## Smaller points

- On p. 467, Player 2 needs the maximum of the lower envelope, not the minimum.
- On p. 472, a prisoner can go free by cooperating with the authorities, not by refusing.
- On p. 474, the last lines of (9.75) and (9.76) need the constants $-1$ and $-2$. The derivatives and the equilibrium do not change.

## Author follow-up

No correspondence is recorded.
