# Prior model odds and the replication verdict

Kanai asked how replications should incorporate earlier findings. In the replication team's subsequent reply, Table 1 lists both the planned confirmatory Bayes factor BF₀₁ and an exploratory factor BF₀ᵣ using an alternative informed by the original study. We use *all 17* effects and keep the two factors paired by effect. A factor in this orientation multiplies prior null-to-alternative odds. At prior alternative-to-null odds t, the posterior favors the alternative exactly when BF < t.

With equal prior odds, effects 12 through 16 favor the null under the confirmatory analysis and the alternative under the exploratory analysis. At the customary factor-of-three evidence threshold, the confirmatory/exploratory counts favoring the null are 8/9. The counts favoring the alternative are 0/1. Thus similar aggregate totals at a stronger cutoff can conceal five individual directional changes at the equal-odds cutoff. The supplied script also changes the prior *model odds* while holding each published factor fixed. Changing those odds is a separate operation from changing the prior *within* the alternative.

Run `python3 verify.py` to replay the paired counts for odds 1/3, 1 and 3 from the transcribed Table 1. This comparison uses published rounded factors. The outcomes share studies and participants. It supplies no independent-binomial inference, causal attribution or judgment of which prior is best. Each setting compares the null with the alternative of that particular analysis.

[Kanai commentary](https://doi.org/10.1016/j.cortex.2015.02.020) · [Boekel et al. reply, Table 1](https://pure.uva.nl/ws/files/61950135/1_s2.0_S001094521500221X_main.pdf)
