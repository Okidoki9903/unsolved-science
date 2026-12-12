using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Numerics;
using System.Security.Cryptography;
using System.Text.Json;

public static partial class BudgetParity
{
    public sealed class Input
    {
        public int leaf { get; set; }
        public int scale { get; set; }
        public int moment_min { get; set; }
        public int moment_max { get; set; }
        public int[] pos { get; set; }
        public int[] neg { get; set; }
        public int[] lag_pos { get; set; }
        public int[] lag_neg { get; set; }
    }

    private sealed class Search
    {
        private readonly Input input;
        private readonly int n, length, cap;
        private readonly long maxPaths;
        private readonly int maxSeconds;
        private readonly Stopwatch timer = Stopwatch.StartNew();
        private readonly ulong half, rhs;
        private readonly UInt128 boardMask;
        private readonly int[] q, checkOrder, w, target;
        private readonly ulong[][] reflectedPairs;
        private readonly UInt128[] right;
        private readonly int[,] minSuffix;
        private readonly ulong[] basis;
        private readonly HashSet<UInt128> solutions;
        private readonly int enumThreshold;
        private ulong pivots, variables;
        private int need;
        private ulong equal;
        private UInt128 fixedOnes;
        private long paths, parityNodes, pruned, affine, balanced, survivors;
        private UInt128 witness;
        private bool stopped;

        public Search(Input data, int cap, long maxPaths = 0, int maxSeconds = 0, bool collect = false)
        {
            input = data;
            n = input.pos.Length;
            length = 2 * n;
            this.cap = cap;
            this.maxPaths = maxPaths;
            this.maxSeconds = maxSeconds;
            enumThreshold = 5;
            if (n < 1 || n > 62 || cap < 0 || cap > n || input.scale < 0 || input.moment_min < 0 ||
                input.moment_max < input.moment_min || input.neg.Length != n ||
                input.lag_pos.Length != length - 1 || input.lag_neg.Length != length - 1)
                throw new ArgumentException("Invalid search dimensions, budget, or interval.");
            foreach (int[] weights in new[] { input.pos, input.neg, input.lag_pos, input.lag_neg })
                if (Array.Exists(weights, value => value < 0))
                    throw new ArgumentException("Negative weight.");
            rhs = 1UL << n;
            half = rhs - 1;
            boardMask = (UInt128.One << length) - UInt128.One;
            right = new UInt128[n];
            basis = new ulong[n];
            q = new int[n + 1];
            w = new int[length];
            target = new int[length];
            checkOrder = new int[length - 1];
            reflectedPairs = new ulong[length][];
            for (int i = 0; i < n; i++)
                right[i] = UInt128.One << (length - i - 1);
            for (int d = 1; d < length; d++)
            {
                w[d] = input.lag_pos[d - 1] + input.lag_neg[d - 1];
                checkOrder[d - 1] = d;
                var pairs = new List<ulong>();
                for (int l = 0; 2 * l + d < length - 1; l++)
                {
                    int r = l + d;
                    pairs.Add((1UL << Math.Min(l, length - 1 - l)) | (1UL << Math.Min(r, length - 1 - r)));
                }
                reflectedPairs[d] = pairs.ToArray();
            }
            Array.Sort(checkOrder, (x, y) => w[x] == w[y] ? x.CompareTo(y) : w[y].CompareTo(w[x]));
            minSuffix = new int[n + 1, 2 * cap + 1];
            for (int i = n - 1; i >= 0; i--)
                for (int h = -cap; h <= cap; h++)
                {
                    int best = input.scale + 1;
                    for (int next = Math.Max(-cap, h - 1); next <= Math.Min(cap, h + 1); next++)
                        best = Math.Min(best, PrefixCost(i, next) + minSuffix[i + 1, next + cap]);
                    minSuffix[i, h + cap] = best;
                }
            if (collect)
                solutions = new HashSet<UInt128>();
        }

        private int PrefixCost(int i, int height) => height < 0 ? -height * input.neg[i] : height * input.pos[i];

        private UInt128 Mirror(ulong low)
        {
            UInt128 answer = 0;
            while (low != 0)
            {
                answer |= right[BitOperations.TrailingZeroCount(low)];
                low &= low - 1;
            }
            return answer;
        }

        private void Walk(int i, int budget, int moment, ulong left, ulong rightSet)
        {
            if (stopped)
                return;
            if (i == n)
            {
                int odd = BitOperations.PopCount(left | rightSet);
                if (((n - odd) & 1) != 0)
                    return;
                if ((maxPaths > 0 && paths == maxPaths) ||
                    ((paths & 4095) == 0 && maxSeconds > 0 && timer.Elapsed.TotalSeconds >= maxSeconds))
                {
                    stopped = true;
                    return;
                }
                paths++;
                if (paths % 1000000 == 0)
                    Console.WriteLine(JsonSerializer.Serialize(Report("RUNNING", null)));
                StartRows(budget, left, rightSet, (n - odd) / 2);
                return;
            }

            ulong bit = 1UL << i;
            int r = n - i - 1;
            for (int delta = -1; delta <= 1; delta++)
            {
                int height = q[i] + delta;
                int m = moment + (2 * i + 1 - length) * delta;
                if (Math.Abs(height) > cap || m + r * r < input.moment_min || m - r * r > input.moment_max)
                    continue;
                int remaining = budget - PrefixCost(i, height);
                if (remaining < minSuffix[i + 1, height + cap])
                    continue;
                q[i + 1] = height;
                Walk(i + 1, remaining, m, delta == 1 ? left | bit : left, delta == -1 ? rightSet | bit : rightSet);
            }
        }

        private int Count(UInt128 ones, UInt128 zeros, int lag) => (int)UInt128.PopCount((ones >> lag) & zeros);

        private void StartRows(int remaining, ulong left, ulong rightSet, int ones)
        {
            equal = half ^ (left | rightSet);
            variables = equal == 0 ? 0 : equal & (equal - 1);
            fixedOnes = left | Mirror(rightSet);
            need = ones;
            int count = BitOperations.PopCount(variables);
            if (need > count)
                return;
            pivots = 0;
            if (count > 0)
            {
                int highest = BitOperations.Log2(variables);
                basis[highest] = variables | ((need & 1) == 0 ? 0UL : rhs);
                pivots = 1UL << highest;
                count--;
            }
            for (int d = 1; d < length; d++)
                target[d] = Math.Min(cap, length - d) - Math.Max(0, q[Math.Min(d, length - d)]);
            BranchRows(0, remaining, remaining, count);
        }

        private void BranchRows(int at, int budget, int total, int dimension)
        {
            while (true)
            {
                parityNodes++;
                if (at == checkOrder.Length || w[checkOrder[at]] == 0 || dimension <= enumThreshold)
                {
                    affine += 1L << dimension;
                    Visit(variables & ~pivots, 0, total);
                    return;
                }
                int d = checkOrder[at++];
                ulong coefficient = 0;
                foreach (ulong pair in reflectedPairs[d])
                    if ((equal & pair) == pair)
                        coefficient ^= pair;
                int constant = Count(fixedOnes, boardMask ^ fixedOnes, d);
                ulong row = (coefficient & variables) | (((constant ^ target[d]) & 1) != 0 ? rhs : 0UL);

                while ((row & half) != 0)
                {
                    int p = BitOperations.Log2(row & half);
                    ulong bit = 1UL << p;
                    if ((pivots & bit) == 0)
                    {
                        basis[p] = row;
                        pivots |= bit;
                        BranchRows(at, budget, total, dimension - 1);
                        if (w[d] <= budget)
                        {
                            basis[p] = row ^ rhs;
                            BranchRows(at, budget - w[d], total, dimension - 1);
                        }
                        pivots ^= bit;
                        return;
                    }
                    row ^= basis[p];
                }

                if (row == rhs)
                {
                    budget -= w[d];
                    if (budget < 0)
                    {
                        pruned++;
                        return;
                    }
                }
            }
        }

        private void Visit(ulong free, ulong value, int budget)
        {
            if (free != 0)
            {
                ulong rest = free & (free - 1);
                Visit(rest, value, budget);
                Visit(rest, value | (free ^ rest), budget);
                return;
            }
            for (ulong all = pivots; all != 0; all &= all - 1)
            {
                int p = BitOperations.TrailingZeroCount(all);
                ulong row = basis[p];
                if (((BitOperations.PopCount(row & value) ^ ((row & rhs) == 0 ? 0 : 1)) & 1) != 0)
                    value |= 1UL << p;
            }
            if (BitOperations.PopCount(value) != need)
                return;
            balanced++;
            UInt128 one = fixedOnes | value | Mirror(value);
            UInt128 zero = boardMask ^ one;
            foreach (int d in checkOrder)
            {
                int directed = Count(one, zero, d);
                int below = target[d] - directed;
                if (below < 0)
                    return;
                budget -= below * w[d];
                if (budget < 0)
                    return;
            }
            survivors++;
            witness = one;
            if (solutions != null)
            {
                if (!solutions.Add(one))
                    throw new InvalidOperationException("Repeated word.");
            }
            else
                stopped = true;
        }

        public string Run()
        {
            Walk(0, input.scale, 0, 0, 0);
            return survivors > 0 ? "SAT" : stopped ? "UNKNOWN" : "EXHAUSTED";
        }

        public object Report(string status, string hash) => new
        {
            input.leaf, input.moment_min, input.moment_max, status, hash, paths, parityNodes,
            pruned, affine, balanced, survivors, witness = survivors == 0 ? null : Word(witness, length),
            elapsed = Math.Round(timer.Elapsed.TotalSeconds, 3)
        };

        public bool Agrees(HashSet<UInt128> expected) => solutions.SetEquals(expected);
    }

    private static string Word(UInt128 word, int length)
    {
        char[] letters = new char[length];
        for (int i = 0; i < length; i++)
            letters[i] = ((word >> i) & UInt128.One) == 0 ? '0' : '1';
        return new string(letters);
    }

    public static void Run(string path, int leaf, int cap, long maxPaths, int maxSeconds)
    {
        byte[] bytes = File.ReadAllBytes(path);
        Input[] rows = JsonSerializer.Deserialize<Input[]>(bytes);
        var search = new Search(rows[leaf], cap, maxPaths, maxSeconds);
        string status = search.Run();
        Console.WriteLine(JsonSerializer.Serialize(search.Report(status, Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant())));
    }

    private static HashSet<UInt128> Literal(Input input, int n, int cap)
    {
        int length = 2 * n;
        var answer = new HashSet<UInt128>();
        int[] lags = new int[2 * length];
        for (int word = 0; word < (1 << length); word++)
        {
            if (BitOperations.PopCount((uint)word) != n)
                continue;
            bool canonical = true;
            for (int i = 0; i < n; i++)
            {
                int p = (word >> i) & 1;
                int r = (word >> (length - 1 - i)) & 1;
                if (p == r)
                {
                    canonical = p == 0;
                    break;
                }
            }
            if (!canonical)
                continue;
            Array.Clear(lags);
            int moment = 0;
            for (int a = 0; a < length; a++)
            {
                if ((word & (1 << a)) == 0)
                    continue;
                moment += 2 * a + 1 - length;
                for (int b = 0; b < length; b++)
                    if ((word & (1 << b)) == 0)
                        lags[length + a - b]++;
            }
            if (moment < input.moment_min || moment > input.moment_max || Array.Exists(lags, d => d > cap))
                continue;
            int cost = 0;
            for (int d = 1; d < length; d++)
            {
                int pos = lags[length + d];
                int neg = lags[length - d];
                int under = Math.Min(cap, length - d) - Math.Max(pos, neg);
                cost += under * (input.lag_pos[d - 1] + input.lag_neg[d - 1]);
                if (d <= n)
                    cost += pos < neg ? (neg - pos) * input.pos[d - 1] : (pos - neg) * input.neg[d - 1];
            }
            if (cost <= input.scale)
                answer.Add((UInt128)word);
        }
        return answer;
    }

    public static void Controls()
    {
        var rng = new Random(34);
        int tests = 0, positive = 0, words = 0, parityActive = 0;
        for (int n = 1; n <= 8; n++)
            for (int sample = 0; sample < 16; sample++)
            {
                var item = new Input
                {
                    scale = sample == 0 ? 0 : rng.Next(20, 80),
                    moment_min = 0, moment_max = sample == 0 ? n * n : rng.Next(n * n + 1),
                    pos = new int[n], neg = new int[n], lag_pos = new int[2 * n - 1], lag_neg = new int[2 * n - 1]
                };
                if (sample > 0)
                    foreach (int[] array in new[] { item.pos, item.neg, item.lag_pos, item.lag_neg })
                        for (int i = 0; i < array.Length; i++)
                            array[i] = rng.Next(5);
                int cap = sample == 0 ? n : rng.Next(n + 1);
                var literal = Literal(item, n, cap);
                var search = new Search(item, cap, collect: true);
                search.Run();
                if (!search.Agrees(literal))
                    throw new InvalidOperationException($"Literal control failed for n={n}, sample={sample}.");
                tests++;
                words += literal.Count;
                if (literal.Count > 0)
                    positive++;
                if (n >= 8 && sample > 0)
                    parityActive++;
            }
        Console.WriteLine(JsonSerializer.Serialize(new { tests, positive, words, parityActive, seed = 34 }));
    }
}
