# Prescribed joint triangles and degree six at hooked orders $4s-1$

Use the [Bang and shifted O'Keefe tables](DENSITY-ONE-THREE.md). For a move word of length $4s-2$, let $k$ count adjacent equal pairs. This is exactly the number of additional triangles placed at the joints of a pure snake. A run of length $r$ contributes $r-1$, also when it occurs at an end.

**Arbitrary placements.** Every distribution of $k$ triangles on any multiset of joints works at final order $4s-1$ if
$$
3k<4s-34 .
$$
If the two middle moves differ, $k<2s-17$ suffices. These are deterministic statements with no degree cap. For example, order 399 permits every distribution of up to 121 additional triangles.

For any binary interval of length $l$ with $E$ adjacent RR pairs and $r$ right letters, $2r\le l+E+1$. Indeed the $r-E$ distinct R runs require at least $r-E-1$ separating letters. The same fact applies to L.

First suppose $k<2s-17$, as holds under either stated threshold whenever the first has eligible cases. In Bang's L normalization let $v=L_F$, let $P,Q$ count RR pairs strictly before and after the central move, and let $b$ count the right moves after it. For an early row selected high, $d=v-L_i$ satisfies
$$
2i+d\le2s+1,\qquad 2d\ge2s-2-i-P,\qquad
3i\le2s+4+P.
$$
In particular $i<s$, since $d\ge0$ and $i=s$ is the unit row. The early high is $v+8s-1+i-d$. The final right endpoint is $v+10s-4-b-\delta$ with $0\le\delta\le3$, and $2b\le2s-1+Q$. For the high to reach that endpoint would require $i-d+b\ge2s-6$. The three inequalities instead give $i-d+b\le s+(2P+Q+5)/2$. Hence the early highs are safe whenever
$$
2P+Q<2s-17.
$$

The other fixed marks remain separated with this repeat budget. Write $m_R$ for the number of R's before F and $m_L$ for L's after F. Each is at least $(2s-3-k)/2$, which exceeds seven. Thus $v\le2s-1-m_R+3<2s-4$, and all four central privates, whose largest is $v+6s+1$, are below B's first high $8s-1+3[w_0=\mathrm L]$. The terminal C high exceeds this central maximum since their difference is $2s-2-b-\delta=m_L-\delta>0$. The first B high is below the final right endpoint as well. If $m_R^{\rm late}=b$, then $v$ is at least the number of early L moves, so the difference between the final right endpoint and B's high is at least the sum of the L counts in the two halves minus a fixed constant (at most eight). Each half contributes more than seven L's by the same interval inequality. Early lows, the unit hole, and late privates are separated by the same strict ordering as in the two-table proof.

In the shifted O'Keefe table normalize the large move to R. Only its **low-K branch** needs to succeed for the comparison. Here $U<K_{\rm low}\le2s+1$, where $U$ is the last left endpoint. A forced early high therefore has $L_i+4s-1-2i\le2s+1$, including an equality with $K_{\rm low}$. Let $p$ count RR repeats before $i$ and $q$ count LL repeats between $i$ and the central move. The intervals are disjoint. Since $L_i\ge(i-p-1)/2$, this implies $3i\ge4s-5-p$. With $u=L_B$ in this table, $2(u-L_i)\le2s-i+q+4$: the suffix has $2s-1-i$ letters, with at most two additional units before B. It follows that
$$
 i-(u-L_i)\ \ge\ s-(p+q+9)/2>3.
$$
The early high $8s-2+i+L_i-[i>s]$ is strictly above the largest late right endpoint $u+8s-2$. It is below the smallest early right endpoint $u+10s-4$. If $i>s$ use $i\le2s-2$; otherwise use $i<s$. All early low privates are at most $4s-2$, and the final left endpoint is below both A and K's privates. The early low privates exclude K's mark by construction. The two middle privates $u+4s-3,u+4s-2$ lie above A since $u>7$, and every late private is higher still. The unit mark occupies its skipped endpoint. Thus a remaining shifted-table failure implies the exact K inequality in the two-table proof. Bang's possible C-against-B collision is then removed by its final width-three jump.

If the central pair is equal, reversing the word exchanges $P,Q$, since the separating central letters are both L in either Bang orientation. If both orientations violate the sufficient inequality then $3(P+Q)\ge4s-34$ and $3k\ge4s-34$. If the central pair differs, the reverse Bang orientation interchanges the letters. A failed orientation needs at least $(2s-17)/2$ RR repeats, while failure of its reverse needs at least that many LL repeats. This would give $k\ge2s-17$.

**Maximum degree six.** The [finite matching and collision checks](degree-six/README.md) cover the remaining $1\le s\le26$. If no run exceeds two letters, then every length-$l$ interval has at least $\lfloor l/3\rfloor$ letters of each type and at most $\lceil2l/3\rceil$. This describes all cut-path cacti with maximum degree six. In Bang's table replace the repeat estimates by
$$
 d\ge\lfloor(2s-1-i)/3\rfloor,\quad b\le\lceil(4s-4)/3\rceil,\quad 2i+d\le2s+1 .
$$
For $s\ge27$ these imply $i-d+b<2s-6$. For $27\le s\le42$, the [checker](density_one_three.py) exhausts the integer bounds on $i,d$. For larger $s$, $d\ge(2s-3-i)/3$ and $b\le(4s-2)/3$ give $5i\le4s+6$ and $i-d+b\le(26s+29)/15<2s-6$. The fixed marks satisfy the same separations as above because every half or central suffix of comparable length contains at least $\lfloor(2s-2)/3\rfloor$ letters of each type. In O'Keefe's low-K branch $2i-L_i\ge2s-2$ implies $i\ge s-1$, and $u-L_i\le\lceil2(2s-1-i)/3\rceil+2$. Hence $i-(u-L_i)>1$ for $s\ge27$, which strictly separates all forced highs from the late right endpoints. The same two-table argument proves every prescribed degree-six cut path at these orders.
