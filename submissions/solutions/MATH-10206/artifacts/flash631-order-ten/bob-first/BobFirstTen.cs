using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

public static class BobFirstTen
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

        public bool StartWithBob()
        {
            Span<int> colors = stackalloc int[4];
            colors.Clear();
            return AliceWins(Full, colors, false);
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


    public sealed class Counts
    {
        public int Graphs { get; set; }
        public int Disconnected { get; set; }
        public int NonThreeColorable { get; set; }
        public int LowerBob { get; set; }
        public int BothAlice { get; set; }
        public int Reversals { get; set; }
        public int Unknown { get; set; }
        public int UpperNotRun { get; set; }
        public long LowStates { get; set; }
        public long HighStates { get; set; }
        public void Add(Counts other)
        {
            Graphs += other.Graphs; Disconnected += other.Disconnected;
            NonThreeColorable += other.NonThreeColorable; LowerBob += other.LowerBob;
            BothAlice += other.BothAlice; Reversals += other.Reversals;
            Unknown += other.Unknown; UpperNotRun += other.UpperNotRun;
            LowStates += other.LowStates; HighStates += other.HighStates;
        }
    }

    public sealed class Case
    {
        public int Index { get; set; }
        public string Code { get; set; } = "";
        public string Low { get; set; } = "";
        public string High { get; set; } = "";
        public string BaselineHigh { get; set; } = "";
    }

    public sealed class Chunk
    {
        public int Start { get; set; }
        public int EndExclusive { get; set; }
        public double CpuSeconds { get; set; }
        public string OutcomeSha256 { get; set; } = "";
        public Counts Counts { get; } = new Counts();
        public List<Case> Reversals { get; } = new List<Case>();
    }

    public sealed class Report
    {
        public string Mode { get; set; } = "";
        public string InputSha256 { get; set; } = "";
        public long InputBytes { get; set; }
        public string OutcomeSha256 { get; set; } = "";
        public int CatalogueRows { get; set; }
        public int SampleSize { get; set; }
        public int SampleSeed { get; set; }
        public int Checkpoints { get; set; }
        public double CpuSeconds { get; set; }
        public double WallSeconds { get; set; }
        public double FilterSolveSeconds { get; set; }
        public double ReferenceSeconds { get; set; }
        public double ProjectedCpuSeconds { get; set; }
        public List<Case> Controls { get; } = new List<Case>();
        public List<Case> Reversals { get; } = new List<Case>();
        public Counts Counts { get; } = new Counts();
    }

    private static (char, char) Decide(int[] graph, Game low, Game high, Counts counts)
    {
        counts.Graphs++;
        if (!Connected(graph)) counts.Disconnected++;
        if (!Bipartite(graph) && !ThreeColorable(graph, Full, 0, 0, 0))
        {
            counts.NonThreeColorable++;
            counts.LowerBob++;
            counts.UpperNotRun++;
            return ('B', '-');
        }
        low.Start(graph);
        bool aliceLow = low.StartWithBob();
        counts.LowStates += low.States;
        if (!aliceLow)
        {
            counts.LowerBob++;
            counts.UpperNotRun++;
            return ('B', '-');
        }
        high.Start(graph);
        bool aliceHigh = high.StartWithBob();
        counts.HighStates += high.States;
        if (aliceHigh) counts.BothAlice++; else counts.Reversals++;
        return ('A', aliceHigh ? 'A' : 'B');
    }

    private static string Hex(byte[] data) => Convert.ToHexString(data).ToLowerInvariant();

    public static Report Run(string input, string journal, string expectedHash, int samples, int seed, int chunkSize)
    {
        if (samples < 0 || samples > CatalogueSize || chunkSize < 1) throw new ArgumentException("Invalid bounds");
        bool pilot = samples != 0;
        var indices = new int[samples];
        var rng = new Random(seed);
        for (int i = 0; i < samples; i++)
        {
            int start = (int)((long)i * CatalogueSize / samples);
            int end = (int)((long)(i + 1) * CatalogueSize / samples);
            indices[i] = start + rng.Next(end - start);
        }
        using var process = Process.GetCurrentProcess();
        double cpuStart = process.TotalProcessorTime.TotalSeconds;
        var clock = Stopwatch.StartNew();
        var report = new Report { Mode = pilot ? "PILOT" : "FULL", SampleSize = samples, SampleSeed = seed,
            InputBytes = new FileInfo(input).Length };
        using var sha = SHA256.Create();
        using var compressed = new FileStream(input, FileMode.Open, FileAccess.Read, FileShare.Read, 65536, FileOptions.SequentialScan);
        using var hashed = new CryptoStream(compressed, sha, CryptoStreamMode.Read);
        using var gzip = new GZipStream(hashed, CompressionMode.Decompress, leaveOpen: true);
        using var stream = new StreamReader(gzip, Encoding.ASCII, false, 65536, leaveOpen: true);
        using var totalHash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        using var chunkHash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        using var log = pilot ? null : new StreamWriter(new FileStream(journal, FileMode.CreateNew, FileAccess.Write, FileShare.Read));
        var chunk = new Chunk();
        int selected = 0;
        long solveTicks = 0, referenceTicks = 0;
        int[] graph = new int[N];
        var low = new Game(3, true);
        var high = new Game(4, true);
        var plainLow = new Game(3, false);
        var plainHigh = new Game(4, false);
        byte[] encoded = new byte[13];
        encoded[9] = (byte)'\t'; encoded[12] = (byte)'\n';

        void Save()
        {
            chunk.EndExclusive = report.CatalogueRows;
            chunk.CpuSeconds = process.TotalProcessorTime.TotalSeconds - cpuStart;
            chunk.OutcomeSha256 = Hex(chunkHash.GetHashAndReset());
            log.WriteLine(JsonSerializer.Serialize(chunk));
            log.Flush();
            report.Counts.Add(chunk.Counts);
            report.Checkpoints++;
            Console.WriteLine($"{chunk.EndExclusive:N0}/{CatalogueSize:N0} rows, reversals {report.Counts.Reversals}, CPU {chunk.CpuSeconds:F2}s");
            chunk = new Chunk { Start = chunk.EndExclusive };
        }

        string line;
        while ((line = stream.ReadLine()) != null)
        {
            int i = report.CatalogueRows++;
            if (pilot && (selected == samples || indices[selected] != i)) continue;
            long phase = Stopwatch.GetTimestamp();
            Decode(line, graph);
            (char a, char b) = Decide(graph, low, high, chunk.Counts);
            solveTicks += Stopwatch.GetTimestamp() - phase;
            string compareHigh = "";
            if (pilot)
            {
                long reference = Stopwatch.GetTimestamp();
                plainLow.Start(graph); plainHigh.Start(graph);
                char checkLow = plainLow.StartWithBob() ? 'A' : 'B';
                char checkHigh = plainHigh.StartWithBob() ? 'A' : 'B';
                if (checkLow != a || b != '-' && checkHigh != b)
                    throw new InvalidOperationException("Bob-start pilot reference disagreement at " + i);
                referenceTicks += Stopwatch.GetTimestamp() - reference;
                compareHigh = checkHigh.ToString();
                if (selected % Math.Max(1, samples / 14) == 0)
                    report.Controls.Add(new Case { Index = i, Code = line, Low = a.ToString(), High = b.ToString(), BaselineHigh = compareHigh });
                selected++;
            }
            if (a == 'A' && b == 'B' && report.Reversals.Count < 100)
            {
                var witness = new Case { Index = i, Code = line, Low = a.ToString(), High = b.ToString(), BaselineHigh = compareHigh };
                report.Reversals.Add(witness); chunk.Reversals.Add(witness);
            }
            Encoding.ASCII.GetBytes(line.AsSpan(), encoded.AsSpan(0, 9));
            encoded[10] = (byte)a; encoded[11] = (byte)b;
            totalHash.AppendData(encoded);
            if (!pilot)
            {
                chunkHash.AppendData(encoded);
                if (chunk.Counts.Graphs == chunkSize) Save();
            }
        }
        if (pilot) report.Counts.Add(chunk.Counts);
        else if (chunk.Counts.Graphs > 0) Save();
        var tail = new byte[1024];
        while (hashed.Read(tail) > 0) { }
        report.InputSha256 = Hex(sha.Hash);
        report.OutcomeSha256 = Hex(totalHash.GetHashAndReset());
        if (report.InputSha256 != expectedHash || report.CatalogueRows != CatalogueSize || (pilot && selected != samples))
            throw new InvalidOperationException("Input hash or inventory mismatch");
        if (!pilot && (report.Counts.Graphs != CatalogueSize || report.Counts.Disconnected != 288597))
            throw new InvalidOperationException("Whole-order inventory mismatch");
        report.CpuSeconds = process.TotalProcessorTime.TotalSeconds - cpuStart;
        report.WallSeconds = clock.Elapsed.TotalSeconds;
        report.FilterSolveSeconds = solveTicks / (double)Stopwatch.Frequency;
        report.ReferenceSeconds = referenceTicks / (double)Stopwatch.Frequency;
        if (pilot)
            report.ProjectedCpuSeconds = Math.Max(1, report.CpuSeconds / report.WallSeconds) *
                (report.FilterSolveSeconds * CatalogueSize / samples + Math.Max(0, report.WallSeconds - report.ReferenceSeconds - report.FilterSolveSeconds));
        return report;
    }
}
