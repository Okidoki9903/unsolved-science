using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

public static class OrderTen
{
    private const int N = 10, Full = (1 << N) - 1, CatalogueSize = 12005168;

    private sealed class Game
    {
        private readonly int palette;
        private readonly bool deadline;
        private readonly Dictionary<ulong, bool> memo = new Dictionary<ulong, bool>();
        private int[] graph = Array.Empty<int>();
        public int States { get; private set; }

        public Game(int palette, bool deadline)
        {
            this.palette = palette;
            this.deadline = deadline;
        }

        public void Start(int[] adjacency)
        {
            memo.Clear();
            States = 0;
            graph = adjacency;
        }

        public bool Opening(int vertex)
        {
            Span<int> colors = stackalloc int[4];
            colors.Clear();
            colors[0] = 1 << vertex;
            return AliceWins(Full ^ colors[0], colors, false);
        }

        private static ulong ColorKey(Span<int> colors)
        {
            int a = colors[0], b = colors[1], c = colors[2], d = colors[3];
            if (a > b) (a, b) = (b, a);
            if (c > d) (c, d) = (d, c);
            if (a > c) (a, c) = (c, a);
            if (b > d) (b, d) = (d, b);
            if (b > c) (b, c) = (c, b);
            return (uint)a | ((ulong)b << N) | ((ulong)c << (2 * N)) | ((ulong)d << (3 * N));
        }

        private bool AliceWins(int open, Span<int> colors, bool alice)
        {
            if (open == 0) return true;
            ulong key = ColorKey(colors);
            if (memo.TryGetValue(key, out bool cached)) return cached;
            States++;

            int mask = (1 << palette) - 1;
            int unused = -1;
            for (int color = 0; color < palette; color++)
                if (colors[color] == 0) { unused = color; break; }

            Span<int> legal = stackalloc int[N];
            Span<int> deadlines = stackalloc int[5];
            deadlines.Clear();
            int danger = 0;
            for (int bits = open; bits != 0; bits &= bits - 1)
            {
                int vertex = BitOperations.TrailingZeroCount((uint)bits);
                int neighbors = graph[vertex];
                int forbidden = 0;
                for (int color = 0; color < palette; color++)
                    if ((neighbors & colors[color]) != 0) forbidden |= 1 << color;
                int available = mask ^ forbidden;
                if (available == 0) return memo[key] = false;
                legal[vertex] = available;
                int missing = BitOperations.PopCount((uint)available);
                if (BitOperations.PopCount((uint)(neighbors & open)) >= missing)
                {
                    danger |= 1 << vertex;
                    deadlines[missing]++;
                }
            }
            if (danger == 0) return memo[key] = true;
            if (deadline)
            {
                int ordered = 0;
                bool safe = true;
                for (int missing = 1; missing <= palette; missing++)
                {
                    if (deadlines[missing] == 0) continue;
                    ordered += deadlines[missing];
                    if (missing <= 2 * (ordered - 1) + (alice ? 0 : 1)) { safe = false; break; }
                }
                if (safe) return memo[key] = true;
            }

            int priority = danger;
            if (!alice)
            {
                priority = 0;
                for (int risks = danger; risks != 0; risks &= risks - 1)
                {
                    int threatened = BitOperations.TrailingZeroCount((uint)risks);
                    int missing = legal[threatened];
                    int neighbors = graph[threatened] & open;
                    priority |= neighbors;
                    if ((missing & (missing - 1)) != 0) continue;
                    for (int bits = neighbors; bits != 0; bits &= bits - 1)
                    {
                        int vertex = BitOperations.TrailingZeroCount((uint)bits);
                        if ((legal[vertex] & missing) != 0) return memo[key] = false;
                    }
                }
            }

            for (int remaining = open; remaining != 0; )
            {
                int first = remaining & priority;
                int vertex = BitOperations.TrailingZeroCount((uint)(first == 0 ? remaining : first));
                int bit = 1 << vertex;
                remaining ^= bit;
                for (int choices = legal[vertex]; choices != 0; choices &= choices - 1)
                {
                    int color = BitOperations.TrailingZeroCount((uint)choices);
                    if (colors[color] == 0 && color != unused) continue;
                    colors[color] |= bit;
                    bool child = AliceWins(open ^ bit, colors, !alice);
                    colors[color] ^= bit;
                    if (child == alice) return memo[key] = alice;
                }
            }
            return memo[key] = !alice;
        }
    }

    public sealed class Counts
    {
        public int Graphs { get; set; }
        public int Disconnected { get; set; }
        public int Bipartite { get; set; }
        public int NonThreeColorable { get; set; }
        public int LowBobGraphs { get; set; }
        public int EmptyBothAlice { get; set; }
        public int EmptyReversalGraphs { get; set; }
        public int DesignatedReversalGraphs { get; set; }
        public long DesignatedReversalOpenings { get; set; }
        public long LowAlice { get; set; }
        public long LowBob { get; set; }
        public long HighAlice { get; set; }
        public long HighBob { get; set; }
        public long HighNotRun { get; set; }
        public long HighByDegree { get; set; }
        public int Unknown { get; set; }
        public long LowStates { get; set; }
        public long HighStates { get; set; }

        public void Add(Counts other)
        {
            Graphs += other.Graphs;
            Disconnected += other.Disconnected;
            Bipartite += other.Bipartite;
            NonThreeColorable += other.NonThreeColorable;
            LowBobGraphs += other.LowBobGraphs;
            EmptyBothAlice += other.EmptyBothAlice;
            EmptyReversalGraphs += other.EmptyReversalGraphs;
            DesignatedReversalGraphs += other.DesignatedReversalGraphs;
            DesignatedReversalOpenings += other.DesignatedReversalOpenings;
            LowAlice += other.LowAlice;
            LowBob += other.LowBob;
            HighAlice += other.HighAlice;
            HighBob += other.HighBob;
            HighNotRun += other.HighNotRun;
            HighByDegree += other.HighByDegree;
            Unknown += other.Unknown;
            LowStates += other.LowStates;
            HighStates += other.HighStates;
        }
    }

    public sealed class Row
    {
        public int Index { get; set; }
        public string Graph6 { get; set; } = "";
        public string Low { get; set; } = "";
        public string High { get; set; } = "";
        public string FullHigh { get; set; } = "";
    }

    public sealed class Batch
    {
        public int Start { get; set; }
        public int EndExclusive { get; set; }
        public double ElapsedSeconds { get; set; }
        public double CpuSeconds { get; set; }
        public string OutcomeSha256 { get; set; } = "";
        public Counts Counts { get; set; } = new Counts();
        public List<Row> Reversals { get; } = new List<Row>();
    }

    public sealed class Report
    {
        public string Mode { get; set; } = "";
        public int CatalogueRows { get; set; }
        public int CatalogueExpected { get; set; } = CatalogueSize;
        public long InputBytes { get; set; }
        public string InputSha256 { get; set; } = "";
        public string OutcomeSha256 { get; set; } = "";
        public int SampleSeed { get; set; }
        public int SampleSize { get; set; }
        public string SampleIndexSha256 { get; set; } = "";
        public double WallSeconds { get; set; }
        public double CpuSeconds { get; set; }
        public double OptimizedSeconds { get; set; }
        public double BaselineSeconds { get; set; }
        public double NonGameSeconds { get; set; }
        public double ProjectedSecondsIncludingScan { get; set; }
        public double MeasuredSpeedup { get; set; }
        public int Checkpoints { get; set; }
        public Counts Counts { get; } = new Counts();
        public List<Row> Controls { get; } = new List<Row>();
        public List<Row> Reversals { get; } = new List<Row>();
        public long[] SectionOptimizedTicks { get; } = new long[30];
        public int[] SectionSampleCounts { get; } = new int[30];
    }

    private static void Decode(string line, int[] graph)
    {
        if (line.Length != 9 || line[0] != 'I' || ((line[8] - 63) & 7) != 0)
            throw new FormatException("Invalid order-ten graph6 row: " + line);
        foreach (char c in line)
            if (c < 63 || c > 126) throw new FormatException("Invalid graph6 character");
        Array.Clear(graph);
        int bit = 0;
        for (int v = 1; v < N; v++)
            for (int w = 0; w < v; w++, bit++)
                if (((line[1 + bit / 6] - 63) & (1 << (5 - bit % 6))) != 0)
                {
                    graph[v] |= 1 << w;
                    graph[w] |= 1 << v;
                }
    }

    private static bool Connected(int[] graph)
    {
        int reached = 1;
        for (int frontier = 1; frontier != 0; )
        {
            int vertex = BitOperations.TrailingZeroCount((uint)frontier);
            frontier &= frontier - 1;
            int fresh = graph[vertex] & ~reached;
            reached |= fresh;
            frontier |= fresh;
        }
        return reached == Full;
    }

    private static bool Bipartite(int[] graph)
    {
        int sides = 0, reached = 0;
        while (reached != Full)
        {
            int start = (Full ^ reached) & -(Full ^ reached);
            int pending = start;
            reached |= start;
            while (pending != 0)
            {
                int vertex = BitOperations.TrailingZeroCount((uint)pending);
                pending &= pending - 1;
                int neighbors = graph[vertex];
                bool inSide = ((1 << vertex) & sides) != 0;
                if ((neighbors & reached & (inSide ? sides : ~sides)) != 0) return false;
                int unseen = neighbors & ~reached;
                if (!inSide) sides |= unseen;
                reached |= unseen;
                pending |= unseen;
            }
        }
        return true;
    }

    private static bool ThreeColorable(int[] graph, int open, int a, int b, int c)
    {
        if (open == 0) return true;
        int chosen = -1, choices = 0, smallest = 4, degree = -1;
        for (int bits = open; bits != 0; bits &= bits - 1)
        {
            int vertex = BitOperations.TrailingZeroCount((uint)bits);
            int neighbors = graph[vertex];
            int legal = ((neighbors & a) == 0 ? 1 : 0) | ((neighbors & b) == 0 ? 2 : 0) |
                        ((neighbors & c) == 0 ? 4 : 0);
            int count = BitOperations.PopCount((uint)legal);
            if (count == 0) return false;
            int maxDegree = BitOperations.PopCount((uint)neighbors);
            if (count < smallest || count == smallest && maxDegree > degree)
            {
                chosen = vertex;
                choices = legal;
                smallest = count;
                degree = maxDegree;
            }
        }
        int bit = 1 << chosen;
        int remaining = open ^ bit;
        if ((choices & 1) != 0 && ThreeColorable(graph, remaining, a | bit, b, c)) return true;
        if (a == 0) return false;
        if ((choices & 2) != 0 && ThreeColorable(graph, remaining, a, b | bit, c)) return true;
        if (b == 0) return false;
        return (choices & 4) != 0 && ThreeColorable(graph, remaining, a, b, c | bit);
    }

    private static bool FastGraph(int[] graph, Game low, Game high, char[] lower, char[] upper, Counts counts)
    {
        counts.Graphs++;
        if (!Connected(graph)) counts.Disconnected++;
        bool bipartite = Bipartite(graph);
        if (bipartite) counts.Bipartite++;
        Array.Fill(upper, '-');
        if (!bipartite && !ThreeColorable(graph, Full, 0, 0, 0))
        {
            Array.Fill(lower, 'B');
            counts.NonThreeColorable++;
            counts.LowBobGraphs++;
            counts.LowBob += N;
            counts.HighNotRun += N;
            return false;
        }

        low.Start(graph);
        int lowerWins = 0;
        for (int v = 0; v < N; v++)
        {
            bool wins = low.Opening(v);
            lower[v] = wins ? 'A' : 'B';
            if (wins) lowerWins++;
        }
        counts.LowStates += low.States;
        counts.LowAlice += lowerWins;
        counts.LowBob += N - lowerWins;
        if (lowerWins == 0)
        {
            counts.LowBobGraphs++;
            counts.HighNotRun += N;
            return false;
        }

        bool byDegree = true;
        foreach (int row in graph)
            if (BitOperations.PopCount((uint)row) >= 4) { byDegree = false; break; }
        high.Start(graph);
        int reverse = 0;
        for (int v = 0; v < N; v++)
        {
            if (lower[v] != 'A') continue;
            upper[v] = byDegree || high.Opening(v) ? 'A' : 'B';
            if (upper[v] == 'B') reverse++;
            else if (byDegree) counts.HighByDegree++;
        }
        if (reverse != 0)
        {
            // Retain all upper answers on any graph with a designated reversal,
            // including the case in which Alice has a different upper opening.
            for (int v = 0; v < N; v++)
                if (upper[v] == '-') upper[v] = high.Opening(v) ? 'A' : 'B';
            counts.DesignatedReversalGraphs++;
            counts.DesignatedReversalOpenings += reverse;
        }
        bool upperAlice = false;
        for (int v = 0; v < N; v++)
        {
            if (upper[v] == 'A') { counts.HighAlice++; upperAlice = true; }
            else if (upper[v] == 'B') counts.HighBob++;
            else counts.HighNotRun++;
        }
        counts.HighStates += high.States;
        if (upperAlice) counts.EmptyBothAlice++;
        else counts.EmptyReversalGraphs++;
        return reverse != 0;
    }

    private static string Hex(byte[] value) => Convert.ToHexString(value).ToLowerInvariant();

    public static Report Run(string input, string journal, int samples, int seed, int chunk, string expectedHash)
    {
        if (samples < 0 || samples > CatalogueSize || chunk < 1) throw new ArgumentException("Invalid run bounds");
        bool pilot = samples > 0;
        int[] indices = new int[samples];
        var rng = new Random(seed);
        for (int i = 0; i < samples; i++)
        {
            int start = (int)((long)i * CatalogueSize / samples);
            int end = (int)((long)(i + 1) * CatalogueSize / samples);
            indices[i] = start + rng.Next(end - start);
        }
        var report = new Report { Mode = pilot ? "PILOT" : "FULL", SampleSeed = seed, SampleSize = samples,
            InputBytes = new FileInfo(input).Length };
        if (pilot) report.SampleIndexSha256 = Hex(SHA256.HashData(Encoding.ASCII.GetBytes(string.Join("\n", indices))));
        var process = Process.GetCurrentProcess();
        double startCpu = process.TotalProcessorTime.TotalSeconds;
        var timer = Stopwatch.StartNew();
        long fastTicks = 0, baseTicks = 0;
        int sample = 0;
        var fastLow = new Game(3, true);
        var fastHigh = new Game(4, true);
        var baseLow = new Game(3, false);
        var baseHigh = new Game(4, false);
        var graph = new int[N];
        var low = new char[N];
        var high = new char[N];
        var fullHigh = new char[N];
        var row = new byte[9 + 1 + N + 1 + N + 1];
        row[9] = (byte)'\t'; row[10 + N] = (byte)'\t'; row[^1] = (byte)'\n';
        using var inputHash = SHA256.Create();
        using var file = new FileStream(input, FileMode.Open, FileAccess.Read, FileShare.Read, 65536, FileOptions.SequentialScan);
        using var hashing = new CryptoStream(file, inputHash, CryptoStreamMode.Read);
        using var gzip = new GZipStream(hashing, CompressionMode.Decompress, leaveOpen: true);
        using var reader = new StreamReader(gzip, Encoding.ASCII, false, 65536, leaveOpen: true);
        using var aggregateHash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        using var batchHash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        using var log = pilot ? null : new StreamWriter(new FileStream(journal, FileMode.CreateNew, FileAccess.Write, FileShare.Read));
        var batch = new Batch();

        void Checkpoint()
        {
            batch.EndExclusive = report.CatalogueRows;
            batch.OutcomeSha256 = Hex(batchHash.GetHashAndReset());
            batch.ElapsedSeconds = timer.Elapsed.TotalSeconds;
            batch.CpuSeconds = process.TotalProcessorTime.TotalSeconds - startCpu;
            log.WriteLine(JsonSerializer.Serialize(batch));
            log.Flush();
            report.Counts.Add(batch.Counts);
            Console.WriteLine($"checkpoint {batch.EndExclusive:N0}/{CatalogueSize:N0}, " +
                $"reversal graphs {report.Counts.DesignatedReversalGraphs}, elapsed {batch.ElapsedSeconds:F1}s, CPU {batch.CpuSeconds:F1}s");
            report.Checkpoints++;
            batch = new Batch { Start = batch.EndExclusive };
        }

        string line;
        while ((line = reader.ReadLine()) != null)
        {
            int index = report.CatalogueRows++;
            if (pilot && (sample == samples || indices[sample] != index)) continue;
            long started = Stopwatch.GetTimestamp();
            Decode(line, graph);
            bool reversal = FastGraph(graph, fastLow, fastHigh, low, high, batch.Counts);
            long fast = Stopwatch.GetTimestamp() - started;
            fastTicks += fast;
            if (pilot)
            {
                int section = (int)((long)index * report.SectionOptimizedTicks.Length / CatalogueSize);
                report.SectionOptimizedTicks[section] += fast;
                report.SectionSampleCounts[section]++;
                started = Stopwatch.GetTimestamp();
                baseLow.Start(graph);
                baseHigh.Start(graph);
                for (int v = 0; v < N; v++)
                {
                    char checkLow = baseLow.Opening(v) ? 'A' : 'B';
                    fullHigh[v] = baseHigh.Opening(v) ? 'A' : 'B';
                    if (checkLow != low[v] || high[v] != '-' && fullHigh[v] != high[v])
                        throw new InvalidOperationException($"Solver disagreement at catalogue row {index}, opening {v}");
                }
                baseTicks += Stopwatch.GetTimestamp() - started;
                if (sample % Math.Max(1, samples / 12) == 0)
                    report.Controls.Add(new Row { Index = index, Graph6 = line, Low = new string(low),
                        High = new string(high), FullHigh = new string(fullHigh) });
                sample++;
            }
            if (reversal && report.Reversals.Count < 100)
            {
                var witness = new Row { Index = index, Graph6 = line, Low = new string(low), High = new string(high) };
                report.Reversals.Add(witness);
                batch.Reversals.Add(witness);
            }

            Encoding.ASCII.GetBytes(line.AsSpan(), row.AsSpan(0, 9));
            for (int v = 0; v < N; v++) { row[10 + v] = (byte)low[v]; row[11 + N + v] = (byte)high[v]; }
            aggregateHash.AppendData(row);
            if (!pilot)
            {
                batchHash.AppendData(row);
                if (batch.Counts.Graphs == chunk) Checkpoint();
            }
        }
        if (pilot) report.Counts.Add(batch.Counts);
        else if (batch.Counts.Graphs != 0) Checkpoint();

        // Complete the compressed-byte hash even if gzip finished before its
        // consumer requested an explicit end-of-file read from CryptoStream.
        var tail = new byte[1024];
        while (hashing.Read(tail, 0, tail.Length) != 0) { }
        report.InputSha256 = Hex(inputHash.Hash);
        report.OutcomeSha256 = Hex(aggregateHash.GetHashAndReset());
        if (report.CatalogueRows != CatalogueSize || pilot && sample != samples)
            throw new InvalidOperationException("Catalog or sample count mismatch");
        if (expectedHash != "" && report.InputSha256 != expectedHash)
            throw new InvalidOperationException("Compressed input hash mismatch");
        if (!pilot && (report.Counts.Disconnected != 288597 || report.Counts.Graphs != CatalogueSize))
            throw new InvalidOperationException("Full inventory mismatch");
        report.WallSeconds = timer.Elapsed.TotalSeconds;
        report.CpuSeconds = process.TotalProcessorTime.TotalSeconds - startCpu;
        report.OptimizedSeconds = fastTicks / (double)Stopwatch.Frequency;
        report.BaselineSeconds = baseTicks / (double)Stopwatch.Frequency;
        report.NonGameSeconds = Math.Max(0, report.WallSeconds - report.OptimizedSeconds - report.BaselineSeconds);
        if (pilot)
        {
            report.ProjectedSecondsIncludingScan = report.OptimizedSeconds * CatalogueSize / samples + report.NonGameSeconds;
            report.MeasuredSpeedup = report.BaselineSeconds / report.OptimizedSeconds;
        }
        return report;
    }
}
