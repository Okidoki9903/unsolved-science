using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

public static class EmptyTen
{
    private const int N = 10, Full = 1023, GraphCount = 12005168, MinPalette = 4, Palettes = 7;
    private static readonly ulong[] Expanded = ExpandedMasks();

    private static ulong[] ExpandedMasks()
    {
        var value = new ulong[Full + 1];
        for (int mask = 1; mask <= Full; mask++)
            value[mask] = value[mask & (mask - 1)] | (1UL << (4 * BitOperations.TrailingZeroCount((uint)mask)));
        return value;
    }

    private sealed class Game
    {
        private readonly int[] graph;
        private readonly Dictionary<ulong, bool> memo = new Dictionary<ulong, bool>();
        private int palette;
        public long States { get; private set; }

        public Game(int[] graph) { this.graph = graph; }

        public bool Empty(int k)
        {
            palette = k;
            memo.Clear();
            States = 0;
            Span<int> colors = stackalloc int[k];
            colors.Clear();
            return Visit(Full, colors, true);
        }

        private static ulong Key(Span<int> colors)
        {
            Span<int> sorted = stackalloc int[9];
            int count = 0;
            foreach (int color in colors)
            {
                if (color == 0) continue;
                int i = count++;
                while (i > 0 && sorted[i - 1] > color) { sorted[i] = sorted[i - 1]; i--; }
                sorted[i] = color;
            }
            ulong key = 0;
            for (int i = 0; i < count; i++) key |= Expanded[sorted[i]] * (uint)(i + 1);
            return key;
        }

        private bool Visit(int open, Span<int> colors, bool alice)
        {
            if (open == 0) return true;
            ulong key = Key(colors);
            if (memo.TryGetValue(key, out bool cached)) return cached;
            States++;
            int all = (1 << palette) - 1;
            int emptyClass = -1;
            for (int c = 0; c < palette; c++)
                if (colors[c] == 0) { emptyClass = c; break; }
            Span<int> legal = stackalloc int[N];
            Span<int> deadlines = stackalloc int[N];
            deadlines.Clear();
            int danger = 0;
            for (int bits = open; bits != 0; bits &= bits - 1)
            {
                int v = BitOperations.TrailingZeroCount((uint)bits);
                int neighbors = graph[v];
                int available = all;
                for (int c = 0; c < palette; c++)
                    if ((neighbors & colors[c]) != 0) available ^= 1 << c;
                if (available == 0) return memo[key] = false;
                legal[v] = available;
                int missing = BitOperations.PopCount((uint)available);
                if (BitOperations.PopCount((uint)(neighbors & open)) >= missing)
                {
                    danger |= 1 << v;
                    deadlines[missing]++;
                }
            }
            int planned = 0;
            bool scheduled = true;
            for (int missing = 1; missing <= palette; missing++)
            {
                if (deadlines[missing] == 0) continue;
                planned += deadlines[missing];
                if (missing <= 2 * (planned - 1) + (alice ? 0 : 1)) { scheduled = false; break; }
            }
            if (scheduled) return memo[key] = true;

            int priority = danger;
            if (!alice)
            {
                priority = 0;
                for (int risks = danger; risks != 0; risks &= risks - 1)
                {
                    int target = BitOperations.TrailingZeroCount((uint)risks);
                    int neighbors = graph[target] & open;
                    priority |= neighbors;
                    int missing = legal[target];
                    if ((missing & (missing - 1)) != 0) continue;
                    for (int bits = neighbors; bits != 0; bits &= bits - 1)
                    {
                        int v = BitOperations.TrailingZeroCount((uint)bits);
                        if ((legal[v] & missing) != 0) return memo[key] = false;
                    }
                }
            }
            for (int remaining = open; remaining != 0; )
            {
                int first = remaining & priority;
                int v = BitOperations.TrailingZeroCount((uint)(first == 0 ? remaining : first));
                int bit = 1 << v;
                remaining ^= bit;
                for (int choices = legal[v]; choices != 0; choices &= choices - 1)
                {
                    int c = BitOperations.TrailingZeroCount((uint)choices);
                    if (colors[c] == 0 && c != emptyClass) continue;
                    colors[c] |= bit;
                    bool child = Visit(open ^ bit, colors, !alice);
                    colors[c] ^= bit;
                    if (child == alice) return memo[key] = alice;
                }
            }
            return memo[key] = !alice;
        }
    }

    private sealed class FrontierGame
    {
        private const ulong Repeated = (1UL << 50) | (1UL << 40) | (1UL << 30) | (1UL << 20) | (1UL << 10) | 1UL;
        private readonly int[] graph;
        private readonly Dictionary<ulong, bool> memo = new Dictionary<ulong, bool>();
        private int palette;
        public long States { get; private set; }

        public FrontierGame(int[] graph) { this.graph = graph; }

        public bool Empty(int k)
        {
            palette = k;
            memo.Clear();
            States = 0;
            return Visit(Full, true);
        }

        private ulong Canonical(ulong state)
        {
            ulong a = (state >> 10) & Full, b = (state >> 20) & Full;
            ulong c = (state >> 30) & Full, d = (state >> 40) & Full;
            if (a > b) (a, b) = (b, a);
            if (c > d) (c, d) = (d, c);
            if (a > c) (a, c) = (c, a);
            if (b > d) (b, d) = (d, b);
            if (b > c) (b, c) = (c, b);
            ulong e = 0;
            if (palette == 5)
            {
                e = state >> 50;
                if (d > e) (d, e) = (e, d);
                if (c > d) (c, d) = (d, c);
                if (b > c) (b, c) = (c, b);
                if (a > b) (a, b) = (b, a);
            }
            return (state & Full) | (a << 10) | (b << 20) | (c << 30) | (d << 40) | (e << 50);
        }

        private bool Visit(ulong state, bool alice)
        {
            int open = (int)(state & Full);
            if (open == 0) return true;
            if (memo.TryGetValue(state, out bool cached)) return cached;
            States++;

            // One color bit mask per distinct pattern of forbidden vertices.
            Span<int> blocked = stackalloc int[5];
            int representatives = 0;
            int prior = -1;
            for (int c = 0; c < palette; c++)
            {
                int forbidden = (int)((state >> (10 * (c + 1))) & Full);
                blocked[c] = forbidden;
                if (forbidden != prior) representatives |= 1 << c;
                prior = forbidden;
            }
            int all = (1 << palette) - 1;
            Span<int> legal = stackalloc int[N];
            Span<int> deadlines = stackalloc int[6];
            deadlines.Clear();
            int danger = 0;
            for (int bits = open; bits != 0; bits &= bits - 1)
            {
                int v = BitOperations.TrailingZeroCount((uint)bits);
                int bit = 1 << v;
                int available = all;
                for (int c = 0; c < palette; c++)
                    if ((blocked[c] & bit) != 0) available ^= 1 << c;
                if (available == 0) return memo[state] = false;
                legal[v] = available;
                int missing = BitOperations.PopCount((uint)available);
                if (BitOperations.PopCount((uint)(graph[v] & open)) >= missing)
                {
                    danger |= bit;
                    deadlines[missing]++;
                }
            }
            int scheduled = 0;
            bool safe = true;
            for (int missing = 1; missing <= palette; missing++)
            {
                if (deadlines[missing] == 0) continue;
                scheduled += deadlines[missing];
                if (missing <= 2 * (scheduled - 1) + (alice ? 0 : 1)) { safe = false; break; }
            }
            if (safe) return memo[state] = true;

            int priority = danger;
            if (!alice)
            {
                priority = 0;
                for (int risks = danger; risks != 0; risks &= risks - 1)
                {
                    int v = BitOperations.TrailingZeroCount((uint)risks);
                    int missing = legal[v];
                    int neighbors = graph[v] & open;
                    priority |= neighbors;
                    if ((missing & (missing - 1)) != 0) continue;
                    for (int bits = neighbors; bits != 0; bits &= bits - 1)
                        if ((legal[BitOperations.TrailingZeroCount((uint)bits)] & missing) != 0)
                            return memo[state] = false;
                }
            }

            bool neutral = false;
            for (int remaining = open; remaining != 0; )
            {
                int first = remaining & priority;
                int v = BitOperations.TrailingZeroCount((uint)(first == 0 ? remaining : first));
                int bit = 1 << v;
                remaining ^= bit;
                int neighbors = graph[v] & open;
                ulong cleared = state & ~((ulong)bit * Repeated);
                if (neighbors == 0)
                {
                    // Silent vertices change only the number of waiting moves.
                    if (neutral) continue;
                    neutral = true;
                    if (Visit(Canonical(cleared), !alice) == alice) return memo[state] = alice;
                    continue;
                }
                for (int choices = legal[v] & representatives; choices != 0; choices &= choices - 1)
                {
                    int c = BitOperations.TrailingZeroCount((uint)choices);
                    ulong child = cleared | ((ulong)neighbors << (10 * (c + 1)));
                    if (Visit(Canonical(child), !alice) == alice) return memo[state] = alice;
                }
            }
            return memo[state] = !alice;
        }
    }

    private sealed class MarkingGame
    {
        private readonly int[] graph;
        private readonly byte[] memo = new byte[Full + 1];
        private int limit, risk;
        public int States { get; private set; }

        public MarkingGame(int[] graph) { this.graph = graph; }

        public bool Empty(int palette)
        {
            limit = palette;
            risk = 0;
            for (int v = 0; v < N; v++)
                if (BitOperations.PopCount((uint)graph[v]) >= limit) risk |= 1 << v;
            Array.Clear(memo);
            States = 0;
            return Visit(Full, true);
        }

        private bool Visit(int open, bool alice)
        {
            if ((open & risk) == 0) return true;
            if (memo[open] != 0) return memo[open] == 1;
            States++;
            Span<int> deadlines = stackalloc int[7];
            deadlines.Clear();
            int marked = Full ^ open;
            int priority = open & risk;
            for (int vertices = priority; vertices != 0; vertices &= vertices - 1)
            {
                int v = BitOperations.TrailingZeroCount((uint)vertices);
                int missing = limit - BitOperations.PopCount((uint)(graph[v] & marked));
                if (missing <= 0 || (!alice && missing == 1)) { memo[open] = 2; return false; }
                deadlines[missing]++;
            }
            bool safe = true;
            int scheduled = 0;
            for (int missing = 1; missing <= limit; missing++)
            {
                if (deadlines[missing] == 0) continue;
                scheduled += deadlines[missing];
                if (missing <= 2 * (scheduled - 1) + (alice ? 0 : 1)) { safe = false; break; }
            }
            if (safe) { memo[open] = 1; return true; }
            if (!alice)
            {
                int neighbors = 0;
                for (int bits = priority; bits != 0; bits &= bits - 1)
                    neighbors |= graph[BitOperations.TrailingZeroCount((uint)bits)];
                priority = neighbors & open;
            }
            for (int remaining = open; remaining != 0; )
            {
                int first = remaining & priority;
                int candidates = first == 0 ? remaining : first;
                int bit = candidates & -candidates;
                remaining ^= bit;
                if (Visit(open ^ bit, !alice) == alice) { memo[open] = alice ? (byte)1 : (byte)2; return alice; }
            }
            memo[open] = alice ? (byte)2 : (byte)1;
            return !alice;
        }
    }

    private static bool Colorable(int[] graph, int open, Span<int> classes, int used)
    {
        if (open == 0) return true;
        int selected = -1, available = 0, min = N + 1, maxDegree = -1;
        int all = (1 << classes.Length) - 1;
        for (int bits = open; bits != 0; bits &= bits - 1)
        {
            int v = BitOperations.TrailingZeroCount((uint)bits);
            int legal = all;
            for (int i = 0; i < used; i++)
                if ((graph[v] & classes[i]) != 0) legal ^= 1 << i;
            int count = BitOperations.PopCount((uint)legal);
            if (count == 0) return false;
            int degree = BitOperations.PopCount((uint)graph[v]);
            if (count < min || count == min && degree > maxDegree)
            {
                selected = v; available = legal; min = count; maxDegree = degree;
            }
        }
        int bit = 1 << selected;
        available &= (1 << Math.Min(used + 1, classes.Length)) - 1;
        for (; available != 0; available &= available - 1)
        {
            int c = BitOperations.TrailingZeroCount((uint)available);
            classes[c] |= bit;
            bool child = Colorable(graph, open ^ bit, classes, Math.Max(used, c + 1));
            classes[c] ^= bit;
            if (child) return true;
        }
        return false;
    }

    public sealed class Counts
    {
        public int Graphs { get; set; }
        public int Disconnected { get; set; }
        public long[] Alice { get; } = new long[Palettes];
        public long[] Bob { get; } = new long[Palettes];
        public long[] ByDegree { get; } = new long[Palettes];
        public long[] ByStaticNonColorable { get; } = new long[Palettes];
        public long[] ByMarking { get; } = new long[Palettes];
        public long[] NotRun { get; } = new long[Palettes];
        public long[] GameStates { get; } = new long[Palettes];
        public long[] Reversals { get; } = new long[Palettes - 1];
        public long[] PairsByLowerBob { get; } = new long[Palettes - 1];
        public long[] PairsByUpperAlice { get; } = new long[Palettes - 1];
        public long MarkingStates { get; set; }
        public long MarkingTests { get; set; }
        public long Unknown { get; set; }
        public void Add(Counts other)
        {
            Graphs += other.Graphs;
            Disconnected += other.Disconnected;
            Unknown += other.Unknown;
            MarkingStates += other.MarkingStates;
            MarkingTests += other.MarkingTests;
            for (int i = 0; i < Palettes; i++)
            {
                Alice[i] += other.Alice[i]; Bob[i] += other.Bob[i];
                ByDegree[i] += other.ByDegree[i]; ByStaticNonColorable[i] += other.ByStaticNonColorable[i];
                ByMarking[i] += other.ByMarking[i]; NotRun[i] += other.NotRun[i];
                GameStates[i] += other.GameStates[i];
                if (i < Palettes - 1)
                {
                    Reversals[i] += other.Reversals[i];
                    PairsByLowerBob[i] += other.PairsByLowerBob[i];
                    PairsByUpperAlice[i] += other.PairsByUpperAlice[i];
                }
            }
        }
    }

    private sealed class PairSearch
    {
        private readonly int[] graph;
        private readonly Game game;
        private readonly FrontierGame frontier;
        private readonly MarkingGame marker;
        private readonly bool upperFirst, useMarking;
        private readonly char[] answers;
        private readonly long[] timings;
        private int degree, nonColorable, colorable, markingWin, markingLoss;
        private Counts counts;

        public PairSearch(int[] graph, Game game, FrontierGame frontier, char[] answers, long[] timings,
            string strategy, bool marking)
        {
            this.graph = graph; this.game = game; this.frontier = frontier;
            this.answers = answers; this.timings = timings;
            marker = new MarkingGame(graph);
            upperFirst = strategy == "UPPER";
            useMarking = marking;
        }

        private void Set(int k, char outcome) { answers[k - MinPalette] = outcome; }
        private char Get(int k) { return answers[k - MinPalette]; }

        private bool StaticCheck(int k)
        {
            if (Get(k) != '-') return true;
            if (k > degree)
            {
                Set(k, 'A'); counts.ByDegree[k - MinPalette]++;
                return true;
            }
            if (k <= nonColorable)
            {
                Set(k, 'B'); counts.ByStaticNonColorable[k - MinPalette]++;
                return true;
            }
            if (k >= colorable) return false;
            Span<int> classes = stackalloc int[k];
            classes.Clear();
            if (Colorable(graph, Full, classes, 0))
            {
                colorable = k;
                return false;
            }
            nonColorable = k;
            Set(k, 'B'); counts.ByStaticNonColorable[k - MinPalette]++;
            return true;
        }

        private void Query(int k)
        {
            long start = Stopwatch.GetTimestamp();
            if (!StaticCheck(k))
            {
                if (useMarking && k >= 5 && k <= 6 && k < markingWin && k > markingLoss)
                {
                    counts.MarkingTests++;
                    if (marker.Empty(k)) markingWin = k;
                    else markingLoss = k;
                    counts.MarkingStates += marker.States;
                }
                if (k >= markingWin)
                {
                    Set(k, 'A'); counts.ByMarking[k - MinPalette]++;
                }
                else
                {
                    bool wins = k <= 5 ? frontier.Empty(k) : game.Empty(k);
                    counts.GameStates[k - MinPalette] += k <= 5 ? frontier.States : game.States;
                    Set(k, wins ? 'A' : 'B');
                }
            }
            timings[k - MinPalette] += Stopwatch.GetTimestamp() - start;
        }

        public bool Check(string graph6, Counts target)
        {
            degree = Decode(graph6, graph);
            nonColorable = 0; colorable = degree + 1;
            markingWin = 11; markingLoss = 0;
            counts = target;
            counts.Graphs++;
            if (!Connected(graph)) counts.Disconnected++;
            Array.Fill(answers, '-');
            for (int k = Math.Max(MinPalette, degree + 1); k < MinPalette + Palettes; k++)
            {
                Set(k, 'A');
                counts.ByDegree[k - MinPalette]++;
            }
            bool reversal = false;
            for (int k = MinPalette; k < MinPalette + Palettes - 1; k++)
            {
                if (Get(k) == 'B' || Get(k + 1) == 'A') continue;
                long start = Stopwatch.GetTimestamp();
                StaticCheck(k);
                timings[k - MinPalette] += Stopwatch.GetTimestamp() - start;
                if (Get(k) == 'B') continue;
                if (upperFirst)
                {
                    Query(k + 1);
                    if (Get(k + 1) == 'B') Query(k);
                }
                else
                {
                    Query(k);
                    if (Get(k) == 'A') Query(k + 1);
                }
                if (Get(k) == 'A' && Get(k + 1) == 'B') reversal = true;
                else if (Get(k) != 'B' && Get(k + 1) != 'A')
                    throw new InvalidOperationException("Unresolved implication at " + graph6);
            }
            if (reversal)
                for (int k = MinPalette; k < MinPalette + Palettes; k++) Query(k);
            for (int i = 0; i < Palettes; i++)
            {
                if (answers[i] == 'A') counts.Alice[i]++;
                else if (answers[i] == 'B') counts.Bob[i]++;
                else counts.NotRun[i]++;
            }
            return RecordPairs(answers, counts);
        }
    }

    private static bool RecordPairs(char[] answers, Counts counts)
    {
        bool reversal = false;
        for (int i = 0; i < Palettes - 1; i++)
        {
            if (answers[i] == 'B') counts.PairsByLowerBob[i]++;
            else if (answers[i + 1] == 'A') counts.PairsByUpperAlice[i]++;
            else if (answers[i] == 'A' && answers[i + 1] == 'B')
            { counts.Reversals[i]++; reversal = true; }
            else throw new InvalidOperationException("Unclassified adjacent pair");
        }
        return reversal;
    }

    public sealed class Row
    {
        public int Index { get; set; }
        public string Graph6 { get; set; } = "";
        public string Outcomes { get; set; } = "";
        public string Reference { get; set; } = "";
    }

    public sealed class Batch
    {
        public int Start { get; set; }
        public int EndExclusive { get; set; }
        public double CpuSeconds { get; set; }
        public double WallSeconds { get; set; }
        public string OutcomeSha256 { get; set; } = "";
        public Counts Counts { get; } = new Counts();
        public List<Row> ReversalRows { get; } = new List<Row>();
    }

    public sealed class Report
    {
        public string Mode { get; set; } = "";
        public string Strategy { get; set; } = "";
        public bool Marking { get; set; }
        public int CatalogueRows { get; set; }
        public int SampleSeed { get; set; }
        public int SampleSize { get; set; }
        public string SampleIndexSha256 { get; set; } = "";
        public string InputSha256 { get; set; } = "";
        public long InputBytes { get; set; }
        public string OutcomeSha256 { get; set; } = "";
        public double WallSeconds { get; set; }
        public double CpuSeconds { get; set; }
        public double ScanAndReportSeconds { get; set; }
        public double ProjectedCpuSeconds { get; set; }
        public double ProjectedWallSeconds { get; set; }
        public int ReferenceChecks { get; set; }
        public double ReferenceSeconds { get; set; }
        public double[] PaletteSeconds { get; } = new double[Palettes];
        public long[] SectionTicks { get; } = new long[30];
        public int[] SectionSamples { get; } = new int[30];
        public int Checkpoints { get; set; }
        public Counts Counts { get; } = new Counts();
        public List<Row> Controls { get; } = new List<Row>();
        public List<Row> ReversalRows { get; } = new List<Row>();
    }

    private static int Decode(string line, int[] graph)
    {
        if (line.Length != 9 || line[0] != 'I' || ((line[8] - 63) & 7) != 0)
            throw new FormatException("Invalid graph6 order, length, or padding");
        foreach (char c in line)
            if (c < 63 || c > 126) throw new FormatException("Invalid graph6 character");
        Array.Clear(graph);
        int bit = 0;
        for (int v = 1; v < N; v++)
            for (int w = 0; w < v; w++, bit++)
                if (((line[1 + bit / 6] - 63) & (1 << (5 - bit % 6))) != 0)
                { graph[v] |= 1 << w; graph[w] |= 1 << v; }
        int maximum = 0;
        foreach (int row in graph) maximum = Math.Max(maximum, BitOperations.PopCount((uint)row));
        return maximum;
    }

    private static bool Connected(int[] graph)
    {
        int reached = 1, frontier = 1;
        while (frontier != 0)
        {
            int v = BitOperations.TrailingZeroCount((uint)frontier);
            frontier &= frontier - 1;
            int fresh = graph[v] & ~reached;
            reached |= fresh;
            frontier |= fresh;
        }
        return reached == Full;
    }

    private static bool Classify(string graph6, int[] graph, Game game, FrontierGame frontier, char[] answer,
        Counts counts, long[] paletteTicks, bool compare, ref long referenceTicks, ref int referenceChecks)
    {
        int maximum = Decode(graph6, graph);
        counts.Graphs++;
        if (!Connected(graph)) counts.Disconnected++;
        bool colorable = false;
        Span<int> classes = stackalloc int[9];
        classes.Clear();
        for (int i = 0; i < Palettes; i++)
        {
            long start = Stopwatch.GetTimestamp();
            long reference = 0;
            int k = i + MinPalette;
            bool wins;
            if (k > maximum) { wins = true; counts.ByDegree[i]++; }
            else
            {
                // Static proper colorability is monotone. Game outcomes are
                // never reused across different palettes.
                colorable = colorable || Colorable(graph, Full, classes[..k], 0);
                if (!colorable) { wins = false; counts.ByStaticNonColorable[i]++; }
                else if (k > 5) { wins = game.Empty(k); counts.GameStates[i] += game.States; }
                else
                {
                    wins = frontier.Empty(k);
                    counts.GameStates[i] += frontier.States;
                    if (compare)
                    {
                        long control = Stopwatch.GetTimestamp();
                        if (game.Empty(k) != wins) throw new InvalidOperationException($"Order-ten palette {k} solver disagreement: {graph6}");
                        reference = Stopwatch.GetTimestamp() - control;
                        referenceChecks++;
                    }
                }
            }
            answer[i] = wins ? 'A' : 'B';
            if (wins) counts.Alice[i]++; else counts.Bob[i]++;
            paletteTicks[i] += Stopwatch.GetTimestamp() - start - reference;
            referenceTicks += reference;
        }
        return RecordPairs(answer, counts);
    }

    private static string Hex(byte[] value) => Convert.ToHexString(value).ToLowerInvariant();

    public static Report Run(string filename, string journal, string expectedHash, int samples, int seed, int chunk,
        string strategy, bool marking)
    {
        if (samples < 0 || samples > GraphCount || chunk < 1) throw new ArgumentException("Invalid bounds");
        bool pilot = samples > 0;
        var rng = new Random(seed);
        int[] indices = new int[samples];
        for (int i = 0; i < samples; i++)
        {
            int start = (int)((long)i * GraphCount / samples);
            int end = (int)((long)(i + 1) * GraphCount / samples);
            indices[i] = start + rng.Next(end - start);
        }
        using var process = Process.GetCurrentProcess();
        double started = process.TotalProcessorTime.TotalSeconds;
        var watch = Stopwatch.StartNew();
        var report = new Report { Mode = pilot ? "PILOT" : "FULL", SampleSize = samples, SampleSeed = seed,
            Strategy = strategy, Marking = marking,
            InputBytes = new FileInfo(filename).Length };
        if (pilot) report.SampleIndexSha256 = Hex(SHA256.HashData(Encoding.ASCII.GetBytes(string.Join("\n", indices))));
        var graph = new int[N];
        var game = new Game(graph);
        var frontier = new FrontierGame(graph);
        var outcomes = new char[Palettes];
        var referenceOutcomes = new char[Palettes];
        var paletteTicks = new long[Palettes];
        var referencePaletteTicks = new long[Palettes];
        var referenceCounts = new Counts();
        var pairs = new PairSearch(graph, game, frontier, outcomes, paletteTicks, strategy, marking);
        var encoded = new byte[9 + 1 + Palettes + 1];
        encoded[9] = (byte)'\t'; encoded[^1] = (byte)'\n';
        long gameTicks = 0, referenceTicks = 0;
        int referenceChecks = 0;
        int sample = 0;
        using var hash = SHA256.Create();
        using var file = new FileStream(filename, FileMode.Open, FileAccess.Read, FileShare.Read, 65536, FileOptions.SequentialScan);
        using var source = new CryptoStream(file, hash, CryptoStreamMode.Read);
        using var gzip = new GZipStream(source, CompressionMode.Decompress, true);
        using var reader = new StreamReader(gzip, Encoding.ASCII, false, 65536, true);
        using var aggregate = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        using var checkpointHash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        using var log = pilot ? null : new StreamWriter(new FileStream(journal, FileMode.CreateNew, FileAccess.Write, FileShare.Read));
        var batch = new Batch();

        void Checkpoint()
        {
            batch.EndExclusive = report.CatalogueRows;
            batch.OutcomeSha256 = Hex(checkpointHash.GetHashAndReset());
            batch.CpuSeconds = process.TotalProcessorTime.TotalSeconds - started;
            batch.WallSeconds = watch.Elapsed.TotalSeconds;
            log.WriteLine(JsonSerializer.Serialize(batch));
            log.Flush();
            report.Counts.Add(batch.Counts);
            report.Checkpoints++;
            Console.WriteLine($"empty-board checkpoint {batch.EndExclusive:N0}/{GraphCount:N0}, elapsed {batch.WallSeconds:F1}s, CPU {batch.CpuSeconds:F1}s");
            batch = new Batch { Start = batch.EndExclusive };
        }

        string line;
        while ((line = reader.ReadLine()) != null)
        {
            int index = report.CatalogueRows++;
            if (pilot && (sample == samples || indices[sample] != index)) continue;
            long start = Stopwatch.GetTimestamp();
            long priorReference = referenceTicks;
            bool reversal;
            if (strategy == "ALL")
                reversal = Classify(line, graph, game, frontier, outcomes, batch.Counts, paletteTicks,
                    pilot, ref referenceTicks, ref referenceChecks);
            else reversal = pairs.Check(line, batch.Counts);
            long ticks = Stopwatch.GetTimestamp() - start - (referenceTicks - priorReference);
            gameTicks += ticks;
            if (pilot)
            {
                if (strategy != "ALL")
                {
                    long reference = Stopwatch.GetTimestamp();
                    long ignoredTicks = 0;
                    int ignoredChecks = 0;
                    bool other = Classify(line, graph, game, frontier, referenceOutcomes, referenceCounts,
                        referencePaletteTicks, false, ref ignoredTicks, ref ignoredChecks);
                    if (other != reversal) throw new InvalidOperationException("Adjacent-pair solver disagreement: " + line);
                    for (int i = 0; i < Palettes; i++)
                    {
                        if (outcomes[i] == '-') continue;
                        if (outcomes[i] != referenceOutcomes[i]) throw new InvalidOperationException("Palette solver disagreement: " + line);
                        referenceChecks++;
                    }
                    referenceTicks += Stopwatch.GetTimestamp() - reference;
                }
                int section = (int)((long) index * 30 / GraphCount);
                report.SectionTicks[section] += ticks;
                report.SectionSamples[section]++;
                if (sample % Math.Max(1, samples / 14) == 0)
                    report.Controls.Add(new Row { Index = index, Graph6 = line, Outcomes = new string(outcomes),
                        Reference = strategy == "ALL" ? new string(outcomes) : new string(referenceOutcomes) });
                sample++;
            }
            if (reversal && report.ReversalRows.Count < 100)
            {
                var row = new Row { Index = index, Graph6 = line, Outcomes = new string(outcomes) };
                report.ReversalRows.Add(row); batch.ReversalRows.Add(row);
            }
            Encoding.ASCII.GetBytes(line.AsSpan(), encoded.AsSpan(0, 9));
            for (int i = 0; i < Palettes; i++) encoded[10 + i] = (byte)outcomes[i];
            aggregate.AppendData(encoded);
            if (!pilot)
            {
                checkpointHash.AppendData(encoded);
                if (batch.Counts.Graphs == chunk) Checkpoint();
            }
        }
        if (pilot) report.Counts.Add(batch.Counts);
        else if (batch.Counts.Graphs != 0) Checkpoint();
        byte[] tail = new byte[1024];
        while (source.Read(tail, 0, tail.Length) != 0) { }
        report.InputSha256 = Hex(hash.Hash);
        report.OutcomeSha256 = Hex(aggregate.GetHashAndReset());
        if (report.InputSha256 != expectedHash || report.CatalogueRows != GraphCount || (pilot && sample != samples))
            throw new InvalidOperationException("Input identity or sample count mismatch");
        if (!pilot && (report.Counts.Graphs != GraphCount || report.Counts.Disconnected != 288597))
            throw new InvalidOperationException("Whole-order inventory mismatch");
        for (int i = 0; i < Palettes; i++) report.PaletteSeconds[i] = paletteTicks[i] / (double)Stopwatch.Frequency;
        report.CpuSeconds = process.TotalProcessorTime.TotalSeconds - started;
        report.WallSeconds = watch.Elapsed.TotalSeconds;
        report.ReferenceChecks = referenceChecks;
        report.ReferenceSeconds = referenceTicks / (double)Stopwatch.Frequency;
        double gameSeconds = gameTicks / (double)Stopwatch.Frequency;
        report.ScanAndReportSeconds = Math.Max(0, report.WallSeconds - gameSeconds - report.ReferenceSeconds);
        if (pilot)
        {
            report.ProjectedWallSeconds = gameSeconds * GraphCount / samples + report.ScanAndReportSeconds;
            report.ProjectedCpuSeconds = report.ProjectedWallSeconds * Math.Max(1, report.CpuSeconds / report.WallSeconds);
        }
        return report;
    }
}
