using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

public static class RootedGame
{
    private sealed class Game
    {
        private readonly int palette;
        private readonly Dictionary<ulong, bool> memo = new Dictionary<ulong, bool>();
        private int[] graph = Array.Empty<int>();
        private int N => graph.Length;
        private int Full => (1 << N)-1;
        public int States { get; private set; }

        public Game(int palette)
        {
            this.palette = palette;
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

        private ulong ColorKey(Span<int> colors)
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
                }
            }
            if (danger == 0) return memo[key] = true;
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

    public static string Dense()
    {
        var low = new Game(3);
        var high = new Game(4);
        var outcomes = new SortedDictionary<string,int>();
        var reversals = new List<string>();
        using var digest = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        long lowerStates = 0, upperStates = 0;
        int total = 0;
        var watch = Stopwatch.StartNew();
        string row;
        while ((row = Console.ReadLine()) != null)
        {
            int[] graph = Array.ConvertAll(row.Split(','),int.Parse);
            if (graph.Length < 1 || graph.Length > 15) throw new InvalidDataException();
            low.Start(graph);
            bool a = low.Opening(0);
            lowerStates += low.States;
            string answer = "BOB/NOT_RUN";
            if (a)
            {
                high.Start(graph);
                bool b = high.Opening(0);
                upperStates += high.States;
                answer = b ? "ALICE/ALICE" : "ALICE/BOB";
                if (!b) reversals.Add(row);
            }
            digest.AppendData(Encoding.UTF8.GetBytes(row + " " + answer + "\n"));
            outcomes.TryGetValue(answer, out int previous);
            outcomes[answer] = previous+1;
            total++;
        }
        return JsonSerializer.Serialize(new{total,outcomes,lowerStates,upperStates,reversals,
            sha256=Convert.ToHexString(digest.GetHashAndReset()).ToLowerInvariant(),
            seconds=watch.Elapsed.TotalSeconds});
    }
}
