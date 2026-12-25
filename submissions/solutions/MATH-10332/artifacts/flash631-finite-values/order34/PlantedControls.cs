using System;
using System.Numerics;
using System.Text.Json;

public static partial class BudgetParity
{
    private static int Reflect(int word, int length)
    {
        int answer = 0;
        for (int i = 0; i < length; i++)
            answer |= ((word >> i) & 1) << (length - 1 - i);
        return answer;
    }

    private static int Moment(int word, int length)
    {
        int answer = 0;
        for (int i = 0; i < length; i++)
            if ((word & (1 << i)) != 0)
                answer += 2 * i + 1 - length;
        return answer;
    }

    public static void PlantedControls()
    {
        const int seed = 34013;
        var random = new Random(seed);
        int checkedWords = 0, changedBudgets = 0, controls = 0, expandedParity = 0;
        for (int n = 3; n <= 9; n++)
        {
            int length = 2 * n;
            int word;
            if (n == 8)
                word = Convert.ToInt32("0011011001101100", 2);
            else
            {
                do { word = random.Next(1 << length); }
                while (BitOperations.PopCount((uint)word) != n);
            }
            int mirrored = Reflect(word, length);
            for (int i = 0; i < n; i++)
            {
                if (((word ^ mirrored) & (1 << i)) != 0)
                    continue;
                if ((word & (1 << i)) != 0)
                    word = ((1 << length) - 1) ^ mirrored;
                break;
            }
            int moment = Moment(word, length);
            if (moment < 0)
            {
                moment = -moment;
                word = Reflect(word, length);
            }

            int[] lags = new int[2 * length];
            int cap = 0;
            for (int a = 0; a < length; a++)
                for (int b = 0; b < length; b++)
                    if (((word >> a) & 1) != 0 && ((word >> b) & 1) == 0)
                        cap = Math.Max(cap, ++lags[length + a - b]);
            var row = new Input
            {
                moment_min = moment, moment_max = moment,
                pos = new int[n], neg = new int[n], lag_pos = new int[length - 1], lag_neg = new int[length - 1]
            };
            for (int d = 1; d < length; d++)
            {
                int top = Math.Min(cap, length - d);
                int plus = top - lags[length + d];
                int minus = top - lags[length - d];
                int weightPlus = plus == 0 ? 13 : random.Next(1, 4);
                int weightMinus = minus == 0 ? 13 : random.Next(1, 4);
                row.lag_pos[d - 1] = weightPlus;
                row.lag_neg[d - 1] = weightMinus;
                int at = Math.Min(d, length - d) - 1;
                row.pos[at] += weightPlus;
                row.neg[at] += weightMinus;
                row.scale += plus * weightPlus + minus * weightMinus;
            }
            int passes = row.scale > 0 ? 2 : 1;
            for (int adjustment = 0; adjustment < passes; adjustment++)
            {
                var literal = Literal(row, n, cap);
                if (literal.Contains((UInt128)word) != (adjustment == 0))
                    throw new InvalidOperationException("Planted word failed its expected budget test.");
                var search = new Search(row, cap, collect: true);
                search.Run();
                if (!search.Agrees(literal))
                    throw new InvalidOperationException($"Planted literal mismatch at n={n} adjustment={adjustment}.");
                JsonElement report = JsonSerializer.SerializeToElement(search.Report("CONTROL", null));
                if (report.GetProperty("parityNodes").GetInt64() > report.GetProperty("paths").GetInt64())
                    expandedParity++;
                controls++;
                checkedWords += literal.Count;
                if (adjustment > 0)
                    changedBudgets++;
                else
                    row.scale--;
            }
        }
        if (expandedParity == 0)
            throw new InvalidOperationException("The planted controls did not exercise lag-parity branching.");
        Console.WriteLine(JsonSerializer.Serialize(new { plantedControls = controls, changedBudgets, checkedWords, expandedParity, seed }));
    }
}
