# First-ruin moment ratio in two-player Dreidel

Conjecture 3 under item 6 of *Open Problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory* asserts that \(\mathbb E[T]^2/\operatorname{Var}(T)=2/(k+1)\), where \(T\) counts the spins before the first ruin with \(k\) players. With two players, each starting with three tokens, the printed protocol gives
\[
\mathbb E[T]=\frac{74156}{17895},\qquad
\mathbb E[T^2]=\frac{3197231876}{106743675},\qquad
\frac{\mathbb E[T]^2}{\operatorname{Var}(T)}=\frac{1374778084}{1023145823}\ne\frac23.
\]
[Dagstuhl source, item 6](https://erikdemaine.org/papers/DagstuhlGames2002Open/paper.pdf#page=3).

## Transition system

Count the spin that leads to ruin. In the printed game both players ante one token initially, so the initial state is \((2,2,2)\). A state \((a,b,p)\) records the active player's balance, the other player's balance and the pot. Independently on each spin, each of the four faces has probability \(1/4\):

- N leaves all three entries unchanged.
- G pays the whole pot to the active player.
- H pays the active player \(\lceil p/2\rceil\).
- S requires the active player to pay two tokens. A player with two tokens spends both and is ruined on this spin. A player with one token spends that last token toward the mandatory payment and is ruined before a second token is needed. Counting an unaffordable mandatory payment as immediate ruin yields the same stop in either case.

If the pot empties, both players pay one token into it. If this ante uses a player's last token, ruin occurs at the preceding spin that emptied the pot. A mandatory payment that costs at least the player's remaining balance ends the first-ruin game at that payment. After any nonterminal spin and its consequent ante, active and inactive roles exchange. This is the standard alternating-turn convention.

There are ten reachable nonterminal states. Each state admits a sequence of at most two faces causing ruin, so the next two spins have conditional probability at least \(1/16\) of ending the game regardless of the current state. Consequently the duration is almost surely finite and all its moments are finite.

## Exact arithmetic

For a nonterminal state \(i\), write \(\mu_i=\mathbb E_i[T]\), \(v_i=\mathbb E_i[T^2]\). Set both moments to zero at the terminal state. Conditional on each first face, \(T=1+T_{\rm next}\). Thus
\[
4\mu_i = 4 + \sum_{f}\mu_{\mathrm{next}(i,f)},\qquad
4v_i = 8\mu_i-4+\sum_f v_{\mathrm{next}(i,f)}.
\]
The sums include repeated destinations if different faces give the same result. If \(P\) is the substochastic transition matrix on the nonterminal states, the bound on ruin in two spins gives \(\|P^2\|_\infty\le 15/16\), so \(I-P\) is invertible. The rational solutions of the displayed systems are the actual moments. Substituting the initial-state moments gives the ratio above.

## A second published convention

The UBC Theory Problem Solving Group page separately asks the same moment-ratio question and records correspondence with Banderier. Its game rounds H down and requires one token on S. Under the stated inability-to-ante rule, extend the same convention to all required payments: a player with zero tokens may keep playing until a required payment cannot be made. In this convention, two players starting with two tokens each give ten nonterminal states and
\[
\mathbb E[T]=\frac{162592}{19519},\qquad
\mathbb E[T^2]=\frac{43715522528}{380991361},\qquad
\frac{\mathbb E[T]^2}{\operatorname{Var}(T)}=\frac{826129952}{539980127}\ne\frac23.
\]
This version is a separate check. [UBC rules and question](https://www.cs.ubc.ca/labs/algorithms/tpsg/dreidel.html).

Vijay and Robinson prove the earlier expected-time order conjectures. The experiments of Zeilberger and Thanatipanonda concern the expected duration. The counterexample here concerns the separate first-ruin moment-ratio equality. [Vijay–Robinson](https://arxiv.org/abs/math/0403404), [Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/dreidel.pdf), [Thanatipanonda](https://doi.org/10.1080/10236198.2019.1691541).

The separate written [large-capital argument](ASYMPTOTIC.md) proves a limit of \(3/2\) under both conventions. The exact finite counterexample above settles the equality as printed, independently of any asymptotic reading.

## Reproduction

Run `python check.py` to enumerate reachable states, check the two-spin absorption property and solve both moment systems using exact fractions. `Certificate.lean` independently takes the rational moments as a certificate, reconstructs the successors from the two rules, and checks transition closure, two-spin absorption paths, each moment equation and both exact ratios by kernel reduction. The moment-equation argument above identifies these rational certificates with stochastic expectations.
