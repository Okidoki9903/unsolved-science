using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Numerics;
using System.Security.Cryptography;
using System.Text.Json;

public static class SphereReplay
{
    public sealed class Input
    {
        public int n { get; set; }
        public int cap { get; set; }
        public int Q { get; set; }
        public int moment { get; set; }
        public int qshift { get; set; }
        public long[][] e { get; set; }
        public long[][] o { get; set; }
        public int[] pos { get; set; }
        public int[] neg { get; set; }
        public int[] lag { get; set; }
    }

    // A prefix row is evaluated from base-three blocks of assigned digits.
    // No dot product is carried across search branches.
    private sealed class TernaryRows
    {
        private const int Width = 5;
        private static readonly int[] Powers = { 1, 3, 9, 27, 81, 243 };
        private readonly int[] code;
        private readonly long[][][] previous;
        private readonly long[] fixedTerm, diagonal;

        public TernaryRows(long[][] matrix, int size, bool hasConstant)
        {
            int offset = hasConstant ? 1 : 0;
            code = new int[(size + Width - 1) / Width];
            previous = new long[size][][];
            fixedTerm = new long[size];
            diagonal = new long[size];
            for (int i = 0; i < size; i++)
            {
                long[] row = matrix[i + offset];
                fixedTerm[i] = hasConstant ? row[0] : 0;
                diagonal[i] = row[i + offset];
                previous[i] = new long[(i + Width - 1) / Width][];
                for (int block = 0; block < previous[i].Length; block++)
                {
                    int start = block * Width;
                    int count = Math.Min(Width, i - start);
                    long[] table = new long[Powers[count]];
                    for (int j = 0; j < count; j++)
                        for (int value = 0; value < Powers[j]; value++)
                        {
                            long coefficient = row[offset + start + j];
                            table[value + Powers[j]] = table[value] + coefficient;
                            table[value + 2*Powers[j]] = table[value] - coefficient;
                        }
                    previous[i][block] = table;
                }
            }
        }

        public long Before(int depth)
        {
            long value = fixedTerm[depth];
            long[][] tables = previous[depth];
            for (int block = 0; block < tables.Length; block++)
                value += tables[block][code[block]];
            return value;
        }

        public long Diagonal(int depth) => diagonal[depth];

        public void Write(int depth, int value, int direction)
        {
            int digit = value < 0 ? 2 : value;
            code[depth / Width] += direction * digit * Powers[depth % Width];
        }
    }

    private sealed class Search
    {
        private readonly Input input;
        private readonly int n, length, prefix;
        private readonly long nodeLimit;
        private readonly UInt128 boardMask;
        private readonly UInt128[] rightSide;
        private readonly ulong rhs, slots;
        private readonly int[] path, lagOrder;
        private readonly ulong[][] pairs;
        private readonly TernaryRows even, odd;
        private readonly ulong[] rows;
        private readonly HashSet<UInt128> solutions;
        private bool interrupted;
        private UInt128? first;
        private long nodes, profiles, consistent, affine, balanced, capCandidates;
        private long oddBudget, evenBudget, orientation, moment, wrongParity, noBalance, inconsistent;
        private ulong pivots;

        public Search(Input data, int prefix, long nodeLimit, bool collect = false)
        {
            input = data;
            n = data.n;
            length = 2 * n;
            this.prefix = prefix;
            this.nodeLimit = nodeLimit;
            if (n < 1 || n > 63 || prefix < 0 || prefix >= n || nodeLimit < 0 ||
                data.cap < 0 || data.cap > n || data.Q < 0 || data.qshift < 0 || data.qshift > 126 ||
                data.moment < 0 || data.pos.Length != n || data.neg.Length != n || data.lag.Length != length - 1)
                throw new ArgumentException("Invalid search data or limit.");
            if (Array.Exists(data.pos, x => x < 0) || Array.Exists(data.neg, x => x < 0) ||
                Array.Exists(data.lag, x => x < 0))
                throw new ArgumentException("Negative cost.");
            Triangle(data.e, n - 1);
            Triangle(data.o, n + 1);
            rhs = 1UL << n;
            slots = rhs - 1;
            boardMask = (UInt128.One << length) - 1;
            rightSide = new UInt128[n];
            rows = new ulong[n];
            for (int i = 0; i < n; i++)
                rightSide[i] = UInt128.One << (length - 1 - i);
            path = new int[n+1];
            even = new TernaryRows(data.e, prefix, false);
            odd = new TernaryRows(data.o, n, true);
            lagOrder = new int[length - 1];
            pairs = new ulong[length][];
            for (int d = 1; d < length; d++)
            {
                lagOrder[d-1] = d;
                var reflected = new List<ulong>();
                for (int i = 0; 2*i+d < length-1; i++)
                {
                    int j = i+d;
                    reflected.Add((1UL << Math.Min(i, length-1-i)) | (1UL << Math.Min(j, length-1-j)));
                }
                pairs[d] = reflected.ToArray();
            }
            Array.Sort(lagOrder, (d, e) => input.lag[e-1].CompareTo(input.lag[d-1]));
            if (collect)
                solutions = new HashSet<UInt128>();
        }

        private static void Triangle(long[][] rows, int count)
        {
            if (rows.Length != count || Array.Exists(rows, r => r.Length != count))
                throw new ArgumentException("Invalid triangular dimensions.");
            for (int i = 0; i < count; i++)
                for (int j = i+1; j < count; j++)
                    if (rows[i][j] != 0)
                        throw new ArgumentException("Factor is not lower triangular.");
        }

        private long Charge(long value) => (long)(((Int128)value*value) >> input.qshift);

        private void Walk(int depth, long cost, int signedMoment, ulong left, ulong right, ulong ones, ulong zeros)
        {
            if (interrupted || (first.HasValue && solutions == null))
                return;
            if (nodeLimit != 0 && nodes == nodeLimit)
            {
                interrupted = true;
                return;
            }
            nodes++;
            if (depth == n)
            {
                if (signedMoment < 0 || signedMoment > input.moment)
                {
                    moment++;
                    return;
                }
                int mismatch = BitOperations.PopCount(left | right);
                if (((n - mismatch) & 1) != 0)
                {
                    wrongParity++;
                    return;
                }
                profiles++;
                Solve(input.Q-cost, left, right, ones, zeros, (n-mismatch)/2);
                return;
            }

            long o = odd.Before(depth), e = depth < prefix ? even.Before(depth) : 0;
            ulong bit = 1UL << depth;
            for (int step = 1; step >= -1; step--)
            {
                int height = path[depth] + step;
                long next = cost + Charge(o + step*odd.Diagonal(depth)) +
                    (height < 0 ? -(long)height*input.neg[depth] : (long)height*input.pos[depth]);
                if (next > input.Q)
                {
                    oddBudget++;
                    continue;
                }
                path[depth+1] = height;
                int updatedMoment = signedMoment + (2*depth+1-length)*step;
                ulong updatedLeft = step == 1 ? left | bit : left;
                ulong updatedRight = step == -1 ? right | bit : right;
                odd.Write(depth, step, 1);
                if (depth >= prefix)
                    Walk(depth+1, next, updatedMoment, updatedLeft, updatedRight, ones, zeros);
                else
                    for (int x = step == 0 ? -1 : 0; x <= 1; x += 2)
                    {
                        // Pick 00 rather than 11 for the first equal mirror pair.
                        if (x == 1 && (ones | zeros) == 0)
                        {
                            orientation++;
                            continue;
                        }
                        long extra = Charge(e+x*even.Diagonal(depth));
                        if (next+extra > input.Q)
                        {
                            evenBudget++;
                            continue;
                        }
                        even.Write(depth, x, 1);
                        Walk(depth+1, next+extra, updatedMoment, updatedLeft, updatedRight,
                             x == 1 ? ones | bit : ones, x == -1 ? zeros | bit : zeros);
                        even.Write(depth, x, -1);
                    }
                odd.Write(depth, step, -1);
            }
        }

        private UInt128 Mirror(ulong value)
        {
            UInt128 result = 0;
            while (value != 0)
            {
                result |= rightSide[BitOperations.TrailingZeroCount(value)];
                value &= value-1;
            }
            return result;
        }

        private bool Insert(ulong row)
        {
            while ((row & slots) != 0)
            {
                int p = BitOperations.Log2(row & slots);
                ulong bit = 1UL << p;
                if ((pivots & bit) == 0)
                {
                    rows[p] = row;
                    pivots |= bit;
                    return true;
                }
                row ^= rows[p];
            }
            return row == 0;
        }

        private int Count(UInt128 a, UInt128 b, int d) => (int)UInt128.PopCount((a >> d) & b);

        private void Solve(long remaining, ulong left, ulong right, ulong ones, ulong zeros, int need)
        {
            ulong equal = slots ^ (left | right);
            ulong variables = equal & ~(ones | zeros);
            need -= BitOperations.PopCount(ones);
            if (need < 0 || need > BitOperations.PopCount(variables))
            {
                noBalance++;
                return;
            }
            UInt128 fixedWord = left | ones | Mirror(right | ones);
            UInt128 fixedOther = boardMask ^ fixedWord;
            pivots = 0;
            if (!Insert(variables | ((need & 1) != 0 ? rhs : 0UL)))
                throw new InvalidOperationException("The prior balance check should make this row consistent.");
            foreach (int d in lagOrder)
            {
                if (input.lag[d-1] <= remaining)
                    break;
                ulong mask = 0;
                foreach (ulong pair in pairs[d])
                    if ((equal & pair) == pair)
                        mask ^= pair;
                int target = Math.Min(input.cap, length-d) - Math.Max(0, path[Math.Min(d,length-d)]);
                int parity = (Count(fixedWord, fixedOther, d) ^ target) & 1;
                if (!Insert((mask & variables) | (parity != 0 ? rhs : 0UL)))
                {
                    inconsistent++;
                    return;
                }
            }
            consistent++;
            ulong choices = variables & ~pivots;
            affine += 1L << BitOperations.PopCount(choices);
            Assign(choices, 0, fixedWord, need);
        }

        private void Assign(ulong choices, ulong bits, UInt128 fixedWord, int need)
        {
            if (choices != 0)
            {
                ulong rest = choices & (choices-1);
                Assign(rest, bits, fixedWord, need);
                Assign(rest, bits | (choices ^ rest), fixedWord, need);
                return;
            }
            for (ulong todo = pivots; todo != 0; todo &= todo-1)
            {
                int p = BitOperations.TrailingZeroCount(todo);
                ulong row = rows[p];
                if (((BitOperations.PopCount(row & bits) ^ ((row & rhs) != 0 ? 1 : 0)) & 1) != 0)
                    bits |= 1UL << p;
            }
            if (BitOperations.PopCount(bits) != need)
                return;
            balanced++;
            UInt128 word = fixedWord | bits | Mirror(bits);
            UInt128 other = boardMask ^ word;
            foreach (int d in lagOrder)
                if (Count(word, other, d) > input.cap || Count(other, word, d) > input.cap)
                    return;
            capCandidates++;
            first ??= word;
            if (solutions != null && !solutions.Add(word))
                throw new InvalidOperationException("The same word is represented more than once.");
        }

        public string Replay()
        {
            Walk(0, Charge(input.o[0][0]), 0, 0, 0, 0, 0);
            return first.HasValue ? "CAP_CANDIDATE" : interrupted ? "UNKNOWN" : "EXHAUSTED";
        }

        public object Summary(string status, string inputHash, double seconds, double cpuSeconds) => new
        {
            inputHash, input.n, input.cap, prefix, nodeLimit, status, nodes, profiles, consistent, affine, balanced,
            capCandidates, hit = first?.ToString("X"), oddBudget, evenBudget, orientation, moment,
            wrongParity, noBalance, inconsistent, seconds, cpuSeconds
        };

        public bool Agrees(HashSet<UInt128> values) => solutions.SetEquals(values);
    }

    public static void Run(string path, int prefix, long nodeLimit)
    {
        byte[] bytes = File.ReadAllBytes(path);
        Input input = JsonSerializer.Deserialize<Input>(bytes);
        using var process = Process.GetCurrentProcess();
        var cpu = process.TotalProcessorTime;
        var timer = Stopwatch.StartNew();
        var replay = new Search(input, prefix, nodeLimit);
        string status = replay.Replay();
        string hash = Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
        Console.WriteLine(JsonSerializer.Serialize(replay.Summary(status, hash, timer.Elapsed.TotalSeconds,
                                                                 (process.TotalProcessorTime-cpu).TotalSeconds)));
    }

    private static long RowCharge(long[] row, int[] vector, int shift)
    {
        long sum = 0;
        for (int i = 0; i < vector.Length; i++)
            sum += row[i]*vector[i];
        return (long)(((Int128)sum*sum) >> shift);
    }

    private static HashSet<UInt128> Direct(Input c, int prefix)
    {
        int n = c.n, length = 2*n;
        int[] e = new int[n-1], o = new int[n+1], differences = new int[2*length];
        var result = new HashSet<UInt128>();
        o[0] = 1;
        for (int word = 0; word < (1 << length); word++)
        {
            if (BitOperations.PopCount((uint)word) != n)
                continue;
            int firstEqual = 0;
            for (int i = 0; i < n; i++)
            {
                int a = (word >> i) & 1, b = (word >> (length-1-i)) & 1;
                o[i+1] = a-b;
                if (i < prefix)
                {
                    e[i] = a+b-1;
                    if (firstEqual == 0)
                        firstEqual = e[i];
                }
            }
            if (firstEqual == 1)
                continue;
            Array.Clear(differences);
            int moment = 0;
            for (int i = 0; i < length; i++)
            {
                if (((word >> i) & 1) == 0)
                    continue;
                moment += 2*i+1-length;
                for (int j = 0; j < length; j++)
                    if (((word >> j) & 1) == 0)
                        differences[length+i-j]++;
            }
            if (moment < 0 || moment > c.moment || Array.Exists(differences, x => x > c.cap))
                continue;
            long cost = 0;
            for (int i = 0; i <= n; i++)
                cost += RowCharge(c.o[i], o, c.qshift);
            for (int i = 0; i < prefix; i++)
                cost += RowCharge(c.e[i], e, c.qshift);
            for (int d = 1; d <= n; d++)
            {
                int q = differences[length-d]-differences[length+d];
                cost += q >= 0 ? (long)q*c.pos[d-1] : -(long)q*c.neg[d-1];
            }
            if (cost > c.Q)
                continue;
            bool permitted = true;
            for (int d = 1; d < length; d++)
            {
                int t = Math.Min(c.cap,length-d)-Math.Max(differences[length+d],differences[length-d]);
                if (c.lag[d-1] > c.Q-cost && (t & 1) != 0)
                    permitted = false;
            }
            if (permitted)
                result.Add((UInt128)word);
        }
        return result;
    }

    public static void Controls()
    {
        const int seed = 63024;
        var random = new Random(seed);
        int tests = 0, positives = 0, compared = 0;
        long binaryWords = 0;
        for (int n = 1; n <= 9; n++)
            for (int sample = 0; sample < 12; sample++)
            {
                int length = 2*n;
                var data = new Input
                {
                    n = n, cap = sample == 0 ? n : random.Next(n+1),
                    Q = sample == 0 ? 100000 : random.Next(5,400), qshift = random.Next(4),
                    moment = sample == 0 ? n*n : random.Next(n*n+1),
                    e = new long[n-1][], o = new long[n+1][],
                    pos = new int[n], neg = new int[n], lag = new int[length-1]
                };
                foreach (long[][] matrix in new[] { data.e, data.o })
                    for (int i = 0; i < matrix.Length; i++)
                    {
                        matrix[i] = new long[matrix.Length];
                        for (int j = 0; j <= i; j++)
                            matrix[i][j] = random.Next(-7,8);
                    }
                foreach (int[] array in new[] { data.pos, data.neg, data.lag })
                    for (int i = 0; i < array.Length; i++)
                        array[i] = random.Next(2*data.Q+1);
                if (sample == 0)
                {
                    Array.Clear(data.pos);
                    Array.Clear(data.neg);
                    Array.Clear(data.lag);
                }
                int prefix = sample == 0 ? n-1 : random.Next(n);
                var actual = new Search(data, prefix, 0, collect: true);
                var expected = Direct(data, prefix);
                string status = actual.Replay();
                if (!actual.Agrees(expected) || (status == "CAP_CANDIDATE") != (expected.Count != 0))
                    throw new InvalidOperationException($"Literal comparison failed at n={n}, sample={sample}, prefix={prefix}.");
                tests++;
                binaryWords += 1L << length;
                compared += expected.Count;
                if (expected.Count > 0)
                    positives++;
            }
        Console.WriteLine(JsonSerializer.Serialize(new { tests, binaryWords, positives, compared, seed }));
    }
}
