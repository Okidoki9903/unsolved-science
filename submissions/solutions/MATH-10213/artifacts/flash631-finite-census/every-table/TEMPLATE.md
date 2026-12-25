# A translated seed and exponentially many tables for the same graph class

Let \(b\) be a budget for the number of triangles missing a marked hub. Choose \(M\equiv4\pmod {12}\) with \(M\ge1024(b+1)\). At every \(n\ge9M+13\) there are at least

\[
       2^t,\qquad t=4\left\lfloor\frac{n-1-3M}{36}\right\rfloor
         >\frac n9-\frac M3-\frac{37}{9},
\]

distinct Skolem tables of order \(n\), **each of which labels every hub-rooted triangular cactus at that order with \(K\le b\) off-hub triangles**. Row order plays no part in the count. Tables are ordinary for \(n\equiv0,1\bmod4\) and hooked otherwise. For the least eligible \(M\), one has \(M\le1024(b+1)+8\), since \(1024(b+1)\) is divisible by four. Thus \(n\ge9216(b+1)+85\) suffices. The lower bound on \(t\) also applies when \(b\) changes with \(n\), subject to the displayed hypotheses.

## Placing the seed anywhere it fits

Take the fixed ordinary table of order \(M\) from the [paired-tip construction](UNIFORM.md). Suppose a valid table of order \(n\ge M\) contains every translated pair \((B+p,B+q)\) for some \(B\ge0\) and every seed pair \((p,q)\). This assumption alone suffices, independently of the method used to fill the remaining rows.

For a given target shape remove \(n-M\) plain hub vanes. This is possible because the \(r\) decorated vanes satisfy \(r\le K\) and \(M\ge K+r\). Label the resulting \(M\)-triangle cactus with the fixed seed, including any optional hub-vane flips. On each seed triangle retain every label in \([0,M]\); replace every label \(M+h\) above \(M\) by \(n+B+h\). On all other table rows \((a,c)\) place \((0,n+a,n+c)\).

To verify the differences, a seed row starts as \((0,M+p,M+q)\), flips to \((0,q-p,M+q)\), or is reflected at a slot \(h\) to \((M+h,h-q,h-p)\). Each row has one short edge of length \(q-p\) joining two marks in the same range, and two long edges \(M+p,M+q\) crossing between the ranges. The translation therefore gives exactly \(q-p,n+B+p,n+B+q\). Different seed marks stay different. Every high in the seed uses one of its own slots. A new row has two distinct high slots outside the translated seed, and meets the seed only at zero. Restoring these \(n-M\) plain vanes proves the required incidence. In a hooked table no vertex can use label \(3n\), since no row uses slot \(2n\).

The seed's at least \(6^K2^{M-r-3K}\) vertex-label sets remain distinct under translation. Each of the other \(n-M\) rows may be flipped independently: its gap lies in \([M+1,n]\), disjoint from every seed low label, and all such gaps differ. This gives at least \(6^K2^{n-r-3K}\) label sets per completion. The count of tables below counts distinct sets of physical slot pairs. Label sets belonging to different tables can coincide.

## Making the family of tables

Set \(d=(M+2)/3\), so \(d\equiv2\bmod4\). Take \(t\) as in the theorem and \(R=M+3t\). This is the largest nonnegative multiple-of-four choice for \(t\) with \(3R+1\le n\). A perfect Langford pairing of length \(t\) and defect \(d\) partitions the physical slots \(1,\ldots,2t\) into pairs with differences \(d,\ldots,d+t-1\). For an even defect Simpson's existence conditions include every \(t\equiv0\bmod4\) with \(t\ge2d-1\). The first such multiple is \(2d\), so \(3(M+6d)+1=9M+13\) is exactly the order threshold for this choice. [Simpson's existence theorem](https://www.sciencedirect.com/science/article/pii/0012365X83900080)

Choose one such base table. Replace each physical slot \(i\) with the ordered triple \(3i-1+u\), \(u=-1,0,1\). For each base pair \((a,c)\), independently choose the transposition \(\pi\) exchanging \(-1,0\), or the one exchanging \(0,1\). Pair the three slots above \(a\) with those above \(c\) by

\[
                 (3a-1+u,\ 3c-1+\pi(u)).
\]

The displacements \(\pi(u)-u\) are \(-1,0,1\) in some order, hence the three differences are \(3(c-a)-1,3(c-a),3(c-a)+1\). Across the base rows these fill \(3d-1,\ldots,3(d+t-1)+1=M+3t\) with first term \(M+1\). All physical slots are used because each \(\pi\) is bijective. In each group of three slots above a fixed \(a\), the partners determine which transposition was chosen. Thus the \(2^t\) choices give distinct sets of physical pairs even after forgetting their order.

Append any one of these length-\(3t\) tables after the seed. The prefix of order \(R\equiv0\bmod4\) is ordinary. For the remaining \(L=n-R\) rows use a fixed Langford table of defect \(D=R+1\), translated past the \(2R\) prefix slots. Here \(L\ge2D-1\), \(D\) is odd, and \(L\equiv n\bmod4\). For residues \(0,1\) the perfect existence condition holds. For residues \(2,3\) the hooked parity holds and the hooked size condition \(L(L-2D+1)+2\ge0\) follows. In the hooked case the tail omits slot \(2L\) and uses \(2L+1\), producing exactly the required hole at \(2n\). The common seed remains present at offset zero in every table. Prefix differences in physical pair sets survive appending the same tail. [Simpson](https://www.sciencedirect.com/science/article/pii/0012365X83900080) · [Exact hypotheses restated in Theorem 2.4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=4)

Exponential lower bounds for Skolem and Langford sequences appear in Abrham's work and in the product construction of López and Muntaner-Batle. The count here specifies what every counted table can label and which rows carry the common seed. [Abrham, Ars Combinatoria 22 (1986), 187–198](https://combinatorialpress.com/ars/vol22/) · [López and Muntaner-Batle](https://arxiv.org/abs/1411.7657)

## Executable checks

Run **python -B template_audit.py**. The executable takes explicit base and terminal Langford tables, checks their slots and gaps, applies the transpositions, and translates literal seed triangles. The existence proof supplies any unprovided witnesses at other admissible orders.

* A four-row seed with one explicitly checked attachment exercises all 16 masks of a four-row perfect base. A perfect terminal table gives \(n=49\), and a literal hooked terminal table with 34 rows of defect 17 gives \(n=50\). Both also exercise moving the seed past the variable block. In the ordinary case the seed moves to the end of the entire table; in the hooked case the terminal block retains the hook's prescribed position. These small examples test the mechanism below the uniform theorem's bound.
* The large seed has \(M=5128\) and four off-hub triangles, forming a depth-two branch on each of the same hub vane's two tips. An extremal perfect Langford pairing of defect \(a\) has \(2a-1\) rows \((x,3a-x)\) for \(1\le x\le a\) and \((x,5a-1-x)\) for \(a+1\le x\le2a-1\). Concatenate two such pairings of defects \(d,3d-1\) to obtain \(t=8d-4\equiv0\bmod4\). At \(n=3R+1\) use the extremal perfect pairing of defect \(R+1\) as terminal table. The replay uses three masks, including a translated seed at the end. It checks each table, every literal row spectrum, vertex and edge inventories, and the graph's rooted shape independently of row order.
* Parameter inequalities are checked at 4,268 pairs \((M,n)\). Negative controls use an absent translated row, a mask outside the allowed range, and an order one below the counting threshold.

[Builder](template.py) · [Replay](template_audit.py) · [Recorded checks](template-replay.json)
