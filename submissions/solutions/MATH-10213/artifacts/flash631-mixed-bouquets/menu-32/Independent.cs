// Build with the .NET Framework 4 C# compiler (see REVIEW.md).
using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Security.Cryptography;
using System.Text;

internal static class Independent
{
    private const int Rows = 32;
    private const int Half = Rows / 2;
    private const int Endpoints = Rows + 1;
    private const int Vertices = 2 * Rows + 1;
    private const int IncidenceNodes = 3 * Rows + 1;
    private const int RightBase = 200;
    private const int PrivateBase = 100;

    private sealed class Choice
    {
        public readonly int Mark;
        public readonly int Left;
        public readonly int Right;

        public Choice(int mark, int left, int right)
        {
            Mark = mark;
            Left = left;
            Right = right;
        }
    }

    private static readonly int[,] Original = new int[Rows, 3];
    private static readonly Choice[][] Options = new Choice[Rows][];
    private static readonly Choice[] Assigned = new Choice[Rows];
    private static readonly int[] Degree = new int[Endpoints];
    private static readonly int[] Parent = Enumerable.Range(0, Endpoints).ToArray();
    private static readonly int[] Size = Enumerable.Repeat(1, Endpoints).ToArray();
    private static readonly long[] Raw = new long[Rows + 1];
    private static readonly HashSet<string>[] Codes = new HashSet<string>[Rows + 1];
    private static readonly List<int[]>[] Samples = new List<int[]>[Rows + 1];
    private static readonly int[] NodeOfLabel = new int[RightBase + 1];
    private static readonly int[,] Neighbors = new int[IncidenceNodes, 3];
    private static readonly int[] IncidenceDegree = new int[IncidenceNodes];
    private static int[] order;
    private static long states;

    private static void Require(bool condition, string message)
    {
        if (!condition)
            throw new InvalidOperationException(message);
    }

    private static void Prepare()
    {
        // Three disjoint label sets with symbolic translations represented literally.
        for (int row = 0; row < Rows; ++row)
        {
            int left = (row + 1) / 2;
            Original[row, 0] = left;
            Original[row, 1] = PrivateBase + left - 2 * row;
            Original[row, 2] = RightBase - row / 2;
        }
        for (int label = 0; label < NodeOfLabel.Length; ++label)
            NodeOfLabel[label] = -1;
        for (int left = 0; left <= Half; ++left)
            NodeOfLabel[left] = left;
        for (int right = 0; right < Half; ++right)
            NodeOfLabel[RightBase - right] = Half + 1 + right;
        for (int row = 0; row < Rows; ++row)
            NodeOfLabel[Original[row, 1]] = Endpoints + row;
        for (int row = 0; row < Rows; ++row)
        {
            var choices = new List<Choice>();
            for (int mark = 0; mark < Rows; ++mark)
            {
                int shift = Original[mark, 1] - Original[row, 1];
                int left = Original[row, 0] + shift;
                int right = Original[row, 2] + shift;
                if (left >= 0 && left <= Half &&
                    right <= RightBase && right > RightBase - Half)
                    choices.Add(new Choice(mark, NodeOfLabel[left], NodeOfLabel[right]));
            }
            Options[row] = choices.ToArray();
        }
        order = Enumerable.Range(0, Rows).OrderBy(row => Options[row].Length).ToArray();
        for (int distance = 0; distance <= Rows; ++distance)
        {
            Codes[distance] = new HashSet<string>(StringComparer.Ordinal);
            Samples[distance] = new List<int[]>();
        }
    }

    private static int Root(int vertex)
    {
        while (Parent[vertex] != vertex)
            vertex = Parent[vertex];
        return vertex;
    }

    private static void Search(int depth, uint used)
    {
        ++states;
        if (depth == Rows)
        {
            CountTree();
            return;
        }
        int row = order[depth];
        foreach (Choice choice in Options[row])
        {
            uint bit = 1u << choice.Mark;
            int left = choice.Left;
            int right = choice.Right;
            bool port = left == 0 || left == Half;
            if ((used & bit) != 0 || Degree[left] == (port ? 1 : 3) ||
                Degree[right] == 3)
                continue;
            int first = Root(left);
            int second = Root(right);
            if (first == second)
                continue;
            if (Size[first] > Size[second])
            {
                int swap = first;
                first = second;
                second = swap;
            }
            Parent[first] = second;
            Size[second] += Size[first];
            ++Degree[left];
            ++Degree[right];
            Assigned[row] = choice;

            Search(depth + 1, used | bit);

            --Degree[left];
            --Degree[right];
            Size[second] -= Size[first];
            Parent[first] = first;
        }
    }

    private static void Link(int vertex, int block)
    {
        Neighbors[vertex, IncidenceDegree[vertex]++] = block;
        Neighbors[block, IncidenceDegree[block]++] = vertex;
    }

    private static void CountTree()
    {
        // Rebuild the actual bipartite incidence tree of the translated rows.
        Array.Clear(IncidenceDegree, 0, IncidenceDegree.Length);
        for (int row = 0; row < Rows; ++row)
        {
            Choice choice = Assigned[row];
            int shift = Original[choice.Mark, 1] - Original[row, 1];
            int block = Vertices + row;
            for (int i = 0; i < 3; ++i)
            {
                int label = Original[row, i] + shift;
                int vertex = NodeOfLabel[label];
                Require(vertex >= 0, "unexpected literal label");
                Link(vertex, block);
                for (int j = 0; j < i; ++j)
                    Require(label - (Original[row, j] + shift) ==
                            Original[row, i] - Original[row, j], "directed difference");
            }
            Require(NodeOfLabel[Original[row, 0] + shift] == choice.Left &&
                    NodeOfLabel[Original[row, 1] + shift] == Endpoints + choice.Mark &&
                    NodeOfLabel[Original[row, 2] + shift] == choice.Right, "wrong label role");
        }
        for (int vertex = 0; vertex < Vertices; ++vertex)
        {
            int degree = IncidenceDegree[vertex];
            Require(degree > 0 && degree <= 3, "missing label or excessive incidence");
            if (vertex == 0 || vertex == Half || vertex >= Endpoints)
                Require(degree == 1, "port or private mark is not a leaf");
        }
        int exitDepth = -1;
        int visited = 0;
        string code = Canonical(0, -1, 0, ref exitDepth, ref visited);
        Require(visited == IncidenceNodes && exitDepth > 0 && exitDepth % 2 == 0,
                "invalid full incidence tree");
        int distance = exitDepth / 2;
        ++Raw[distance];
        if (!Codes[distance].Add(code) || Samples[distance].Count == 4)
            return;
        int[] assignment = Assigned.Select(choice => choice.Mark).ToArray();
        Samples[distance].Add(assignment);
    }

    private static string Canonical(int node, int previous, int depth,
                                    ref int exitDepth, ref int visited)
    {
        ++visited;
        if (node == Half)
            exitDepth = depth;
        char type = node == Half ? 'E' : node < Vertices ? 'V' : 'T';
        string first = "";
        string second = "";
        for (int i = 0; i < IncidenceDegree[node]; ++i)
        {
            int child = Neighbors[node, i];
            if (child == previous)
                continue;
            string code = Canonical(child, node, depth + 1, ref exitDepth, ref visited);
            if (first.Length == 0 || String.CompareOrdinal(code, first) < 0)
            {
                second = first;
                first = code;
            }
            else
            {
                second = code;
            }
        }
        // Every node has at most two children because the root is a leaf.
        return String.Concat(type.ToString(), first, second, ".");
    }

    private static string Digest(IEnumerable<string> codes)
    {
        using (var hash = SHA256.Create())
        {
            var sorted = String.Join("\n", codes.OrderBy(code => code, StringComparer.Ordinal));
            return BitConverter.ToString(hash.ComputeHash(Encoding.ASCII.GetBytes(sorted)))
                .Replace("-", "").ToLowerInvariant();
        }
    }

    private static void Main()
    {
        CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
        Prepare();
        Search(0, 0);
        Console.WriteLine("{{\"rows\":{0},\"states\":{1},\"by_distance\":{{", Rows, states);
        string separator = "";
        for (int distance = 0; distance <= Rows; ++distance)
        {
            if (Raw[distance] == 0)
                continue;
            string samples = String.Join(",", Samples[distance].Select(p =>
                "[" + String.Join(",", p) + "]"));
            Console.Write("{0}\"{1}\":{{\"raw\":{2},\"classes\":{3}," +
                          "\"code_sha256\":\"{4}\",\"samples\":[{5}]}}",
                          separator, distance, Raw[distance], Codes[distance].Count,
                          Digest(Codes[distance]), samples);
            separator = ",\n";
        }
        Console.WriteLine("}}");
    }
}
