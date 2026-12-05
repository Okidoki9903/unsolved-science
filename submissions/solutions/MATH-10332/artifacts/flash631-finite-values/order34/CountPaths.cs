using System;
using System.Collections.Generic;
using System.IO;
using System.Text.Json;

public static class CountPaths
{
    public sealed class Input
    {
        public int leaf { get; set; }
        public int scale { get; set; }
        public int moment_min { get; set; }
        public int moment_max { get; set; }
        public int[] pos { get; set; }
        public int[] neg { get; set; }
    }

    public static void Run(string file)
    {
        foreach (Input row in JsonSerializer.Deserialize<Input[]>(File.ReadAllText(file)))
        {
            int n = row.pos.Length;
            var current = new Dictionary<(int Height, int Cost, int Moment, int Mismatches), ulong>();
            current.Add((0, 0, 0, 0), 1UL);
            int peak = 1;
            for (int i = 0; i < n; i++)
            {
                var next = new Dictionary<(int, int, int, int), ulong>();
                int farther = n - 1 - i;
                foreach (var entry in current)
                {
                    var (height, cost, moment, mismatches) = entry.Key;
                    for (int delta = -1; delta <= 1; delta++)
                    {
                        int h = height + delta;
                        int c = cost + (h < 0 ? -h * row.neg[i] : h * row.pos[i]);
                        int m = moment + (2 * i + 1 - 2 * n) * delta;
                        if (c > row.scale || Math.Abs(m) > row.moment_max + farther * farther)
                            continue;
                        var key = (h, c, m, mismatches + Math.Abs(delta));
                        next.TryGetValue(key, out ulong count);
                        next[key] = count + entry.Value;
                    }
                }
                if (next.Count > 1500000)
                    throw new InvalidOperationException("Path census exceeded its 1,500,000-state memory limit.");
                peak = Math.Max(peak, next.Count);
                current = next;
            }
            ulong[] mismatchCounts = new ulong[n + 1];
            ulong total = 0, nonnegative = 0;
            foreach (var entry in current)
            {
                var (_, _, moment, mismatches) = entry.Key;
                if (((n - mismatches) & 1) != 0 || Math.Abs(moment) < row.moment_min)
                    continue;
                mismatchCounts[mismatches] += entry.Value;
                total += entry.Value;
                if (moment >= 0)
                    nonnegative += entry.Value;
            }
            Console.WriteLine(JsonSerializer.Serialize(new { row.leaf, peak, total, nonnegative, mismatchCounts }));
        }
    }
}
