# Why two outcomes give stochastic mechanisms no cardinal leverage

Börgers's deterministic impossibility (Theorem 1 in the paper) exploits a discrete feature of deterministic mechanisms. Börgers asked whether it survives once stochastic mechanisms are allowed. The paper answers in three parts. UD implementation by a stochastic mechanism is possible only for dictatorial SCFs (Thm 2). UD∞ implementation with only two social outcomes remains dictatorial (Thm 3). With three or more outcomes, non-dictatorial SCFs can be UD∞-implemented by a finite-action stochastic mechanism (Lemma 5 and Thm 4).

Analytical. Take Z={a,b} and u(a)>u(b). A lottery giving a with probability p has expected utility u(b)+p(u(a)−u(b)), which is strictly increasing in p for every such u. So all states in which an agent has a≻b induce the same preference over lotteries, and mixtures of lotteries are again ranked by p. Dominance, whether weak or strict and including dominance by mixed strategies, compares the lotteries induced against each opponent profile. It therefore depends only on these lottery preferences. If every agent's ranking is the same in two states, every round of deletion is the same in both. The two-outcome problem is effectively ordinal, with 2 strict types per agent. Now take Z={a,b,c} with u(a)=1 and u(c)=0. Let θ1 have u(b)=9/10 and θ2 have u(b)=1/10; both are a≻b≻c. A sure b is worth 9/10 in θ1 and 1/10 in θ2, while the lottery ½a+½c is worth 1/2 in both. The ranking flips, by a margin of 2/5 each way. A stochastic mechanism can therefore offer strategies whose dominance relation differs across states with the same ordering, a channel that does not exist when |Z|=2. There are 3! = 6 strict orderings of three outcomes, against 2 for two outcomes.

Shown: the two-outcome case collapses to an ordinal problem. This is consistent with Thm 3 but is not a proof of it. Also shown: an explicit intensity-reversal witness at |Z|=3. Thm 2 shows that this channel does not suffice for non-dictatorial UD implementation, so it cannot by itself explain Thm 4. Not verified: whether Thm 4's construction actually uses intensity differences or some other channel.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `1/2*1+1/2*0` | `1/2` | `1/2` |
| `9/10-1/2` | `2/5` | `2/5` |
| `1/2-1/10` | `2/5` | `2/5` |
| `3*2*1` | `6` | `6` |

### Evidence locations

- Article search phrase “if there are only two social outcomes”.
- Article search phrase “the argument exploits a discrete feature of deterministic”.

[Catalog source](https://doi.org/10.48550/arxiv.2509.20790) · [Full text](https://arxiv.org/pdf/2509.20790)
