# Generating triangular cacti from their incidence-tree centroid

This generator requires only Python's standard library. It generates directly from the desired order and does not read the prior order's catalogue. Output is a sequence of fixed \(3n\)-byte records. Each record names the three vertices of each triangle, using names \(0,\ldots,2n\).

## Two possible centroid types

Give all incidence-tree nodes weight one. A tree centroid is a node such that every component obtained by deleting it contains at most half the nodes. A tree has one centroid or two adjacent centroids. In the latter case, deleting their common edge splits the tree into two equally large halves.

An incidence edge joins a vertex node to a triangle node. Its vertex side is a vertex-rooted triangular cactus with \(k\) triangles, and has \(3k+1\) incidence nodes. Its triangle side has a planted triangle and the rooted cacti beyond its two children. If it contains \(j\) triangles in total, it has \(3j\) incidence nodes. These counts differ modulo three. Thus the halves can never have the same size, and every triangular cactus has a unique centroid. This centroid uses component sizes, whereas the separate certificate checker canonicalizes at the midpoint of a diameter.

Use two recursively enumerated classes. An A-object is a vertex-rooted triangular cactus, including the isolated vertex. A B-object is a planted triangle branch. It consists of a triangle plus an unordered pair of A-objects. An A-object consists of an unordered multiset of B-objects. Each weight is an object's number of triangles. For any positive \(k\), B-objects of weight \(k\) use only A-objects of weights below \(k\). The program computes B at weight \(k\) before computing A at weight \(k\). Unordered choices are made independently within each weight group. Enumerating all weight partitions and using combinations with replacement in each weight group yields each recursive type exactly once.

For a vertex centroid, take a multiset of B-objects with total weight \(n\). Each branch of weight \(k\) must satisfy \(6k<3n+1\). For a triangle centroid, take a multiset of three A-objects with total weight \(n-1\). Each component of weight \(k\) must satisfy \(6k+2<3n+1\). The size inequalities exactly characterize that the marked node is the centroid. The two families are disjoint and every triangular cactus enters precisely one. Computing the two planted families only through \(\lfloor n/2\rfloor\) is sufficient.

## Exact checks and measured generation

The [generator](generate.py) names the centroid first, then names each new pair of vertices when their triangle is attached. Its output precedes any labeling search. The [small control script](generator_controls.py) computed the actual component sizes at the claimed centroid, independently compared diameter-based isomorphism codes, and matched the dissymmetry count for every order through 10. It also compared the two larger generation counts with the recurrence. [Control output](generator-controls.json)

| Order | Vertex centroid | Triangle centroid | Total | Bytes | One-core wall time |
|---:|---:|---:|---:|---:|---:|
| 15 | 123,430 | 198,142 | 321,572 | 14,470,740 | 3.944 s |
| 16 | 738,041 | 325,105 | 1,063,146 | 51,031,008 | 14.119 s |

The generation receipts record the exact output hashes. The finished certificates for both orders have since passed the separate checker; see [the main README](README.md). The generation receipts alone do not verify any labels. [Order 15 receipt](generate15-replay.json) · [Order 16 receipt](generate16-replay.json)

Run `python -I -B -O generate.py 15 graphs15.bin` to generate order 15 into a new path. Substitute 16 for order 16. The command refuses to overwrite an existing file or a partial result. The program writes a same-directory temporary file and renames it after checking the byte count.

The recurrence gives 3,552,563 shapes at order 17. A raw catalogue there would occupy 181,180,713 bytes, and an uncompressed certificate pairing topology with labels would occupy 305,520,423 bytes. No order-17 generation has run.
