# An elementary order-density bound from variable cap sizes

The additive cap allows many possible remainders for a single multiplier. Taking squares of distinct primes as the multipliers gives a finite periodic set of orders with an exactly computable density. The limiting conclusion needs only the infinitude of primes.

**Graph input.** Let k ≥ 8 be divisible by four. For B ≥ 0 with B ≡ 0 or 1 modulo 4 and 7B+1 ≤ k, the additive cap on an ordinary n-triangle snake, n ≥ 4 and n ≡ 0 or 1 modulo 4, gives at least 3^(n−2)/2 pairwise nonisomorphic cacti of order

    N = (6k+1)n + k + 2B.

Their maximum degree is at most 26k+4+4B. For B ≡ 0 the labeling is graceful; for B ≡ 1 it is almost graceful in the sense defined in the [additive-cap proof](ADDITIVE.md). The counting step uses the additive cap and the recoverable old spine. [Local switch proof](LOCAL-TRADES.md)

**Residue count.** Take any prime p ≥ 11. Then t = p² ≡ 1 modulo 24, so k = (t−1)/6 is divisible by four. In a fixed order class N ≡ a modulo 4 take B ≡ i modulo 4, with i = 0 for a = 0,1 and i = 1 for a = 2,3. The old n is then 0 or 1 modulo 4 whenever it is integral. There are exactly

    m₀(t) = floor((t+161)/168),      m₁(t) = floor((t+119)/168)

eligible B. Indeed B runs from i through floor((t−7)/42) in steps of four. The remainders k+2B are distinct modulo t since 0 ≤ k+2B < t/4. Thus as j varies in N = a+4j, exactly mᵢ(t) residues of j modulo t are covered. For any finite set of such primes the Chinese remainder theorem gives the conditional escape density

    Eᵢ = ∏ₚ (1 − mᵢ(p²)/p²).

Every prime in the menu contributes mᵢ(t)/t ≥ 1/192. For t ≥ 392 this follows from m₀ ≥ m₁ ≥ (t−49)/168 ≥ t/192. For p = 11,13,17,19 the smaller counts are respectively 1,1,2,2, which also give the inequality. Hence with h primes, Eᵢ ≤ (191/192)^h. The total density of orders covered by this menu is exactly 1−(E₀+E₁)/2.

**Uniform graph bounds.** Put T = max p² and K = (T−1)/6. At a covered N ≥ 6T the recovered n is greater than N/t−1/4, so n ≥ 4 and (n−2)log(3)−log(2) ≥ N log(3)/(2T). All these orders therefore support at least exp(N log(3)/(2T)) cacti with maximum degree at most 26K+4+4 floor((K−1)/7). Given ε > 0, choosing h with (191/192)^h ≤ ε yields fixed degree and exponential constants for a set of orders of density at least 1−ε. For every f(N) → ∞, the requirements of degree ≤ f(N) and count ≥ exp(N/f(N)) hold on a set of orders of natural density one. To see this, first fix ε and its finite prime menu. For all large enough N, f(N) exceeds both the menu's degree bound and the reciprocal of its exponential constant. The upper density of orders missing either requirement is at most ε, for every ε > 0.

**Independent arithmetic checks.** The entries below are covered densities. Bounds in the first column apply to p; the largest multiplier used can be as large as its square. Products use exact rational arithmetic.

| Prime cutoff | Number of moduli | N ≡ 0,1 | N ≡ 2,3 | Overall |
|---:|---:|---:|---:|---:|
| 47 | 11 | 0.071538649706 | 0.066060550181 | 0.068799599944 |
| 100 | 21 | 0.126019777803 | 0.120371915281 | 0.123195846542 |
| 1000 | 164 | 0.628088181569 | 0.625464948720 | 0.626776565144 |
| 10000 | 1225 | 0.999340145085 | 0.999335464396 | 0.999337804740 |

For the two moduli 121 and 169, direct enumeration of a complete period finds 20160 escapes among 20449 choices in each order class. For primes up to 47, enumerating images and independently dividing orders to recover n and B gives the identical set of 6669 orders through 100000. These tests check the arithmetic consequences of the graph construction. Run `python -I -B check_additive_density.py` in this directory. [Exact checker](check_additive_density.py)
