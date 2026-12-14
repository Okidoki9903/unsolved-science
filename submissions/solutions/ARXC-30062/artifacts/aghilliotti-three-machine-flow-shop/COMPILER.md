# Exact compilation of the three-machine flow-shop algorithm

This note replaces the Parikh and ILP black boxes in the manuscript with an explicit effective construction. The local Python implementation uses exact integer arithmetic. Its preprocessing is large even for some small mixed job-type inputs. The Lean theorem `ThreeMachineFlowShop.exact_deadline_scan` connects valid real-time schedules to binary acceptance by fixed finite tables. `FlowScheduleRunner.native_cases_exact` checks all three constructed phase machines. `FlowCounterProduction.trace_parikh_recognized` connects counter traces to exact grammar inventories. ThreeMachineFlowShop.exact_minimization verifies the exact optimum and counts logarithmically many deadline calls. The implementation below supplies effective preprocessing and a runnable deadline decision tool. The implementation uses its own table enumeration and includes an optional exact Z3 backend.

## Grammar for a one-counter phase

The strip automata in the manuscript can be expanded to edges that increment by one, decrement by one, leave the counter alone, or test that it is zero. Every edge emits either one alphabet letter or the empty word. The control states for an exact test against a constant pop that many times, test zero, and then push the replacement constant. Only transitions intended by the simulator can complete their private intermediate states.

For the suffix, reverse each guarded move first. A move with guard $\boldsymbol{x}\ge\boldsymbol{a}$ and effect $\boldsymbol{d}$ has reverse guard $\boldsymbol{y}\ge\boldsymbol{a}+\boldsymbol{d}$ and effect $-\boldsymbol{d}$. An arbitrary low point initializes the reversed path by selecting a low control state and an arbitrary permitted counter offset. The path terminates at its first high point, whose two coordinates are emitted as tallies. Counts of move labels are preserved under reversal.

For control states $s,t$, the nonterminal $G^b_{s,t}$ describes paths from $(s,z)$ to $(t,z)$ that stay at least $z$. The flag $b$ is zero if $z=0$ and positive if $z>0$. In the positive case the exact value of $z$ is immaterial. If $s=t$ the nonterminal may produce the empty word. For a counter-neutral edge $s\to u$ labeled $a$, the production emits $a$ and continues at $G^b_{u,t}$. This rule also applies to a zero test in the zero-base case. Finally take each push $s\to u$ labeled $a$ and pop $v\to w$ labeled $c$. Use
$$G^b_{s,t} \longrightarrow a G^+_{u,v}\,c G^b_{w,t}.$$
Every run either starts with a neutral edge or starts with a push and has a first return to its base. This gives the grammar's completeness by induction on its run length. Each rule concatenates valid runs or an enclosed excursion, which gives soundness by induction on its derivation. The whole language starts at $G^0_{\mathrm{start},\mathrm{final}}$.

## Production counts

Fix a grammar and consider an alleged count $n_r$ for each production $r$. A production support is the set of productions with strictly positive counts. Counts of terminals are linear expressions in the $n_r$. The two conditions for an actual derivation with these counts are as follows.

- For every nonterminal, the number of production copies with that left-hand side equals the number of its right-hand-side occurrences plus one if it is the start symbol.
- Every used left-hand side is reachable from the start by following left-to-right dependencies of used productions.

An actual derivation satisfies the first condition by counting internal tree nodes and child slots, and the second by tracing its root paths. For sufficiency, create one vertex per production copy and one artificial root with a single start-symbol child slot. Each rule vertex has its ordered nonterminal child slots. Match slots to production vertices of the corresponding left-hand side using the balance conditions. This creates a directed rooted tree component and possibly other components. Every other component has one directed cycle, since every vertex has exactly one incoming edge and the artificial root is the unique exception.

If a type appears in the root component and on another component's cycle, exchange the incoming slots of two matching-type vertices at those locations. This breaks that cycle and attaches the entire component to the root. An exchange with a vertex that lies outside the root component but off a cycle instead trades two hanging subtrees. It leaves the number of cycles the same.

Take any outside cycle vertex and a path of types from the start to its type in the graph of used dependencies. Initially the start type appears in the root component. At each step, a used production with the current left-hand side creates the next type. If its chosen copy is in the root component, its required child is there as well. Otherwise exchange its incoming slot with that of a rooted node of the same type. A cycle is removed if the chosen copy was on a cycle. When it was off a cycle, its former hanging subtree now lies in the root component, bringing the next type. Thus either a cycle was removed along the type path, or at the end the chosen cycle vertex has the same type as a rooted node and a final exchange removes a cycle. Iterate until no cycle remains. The single ordered tree realizes the requested counts. This is a constructive form of the connected-support production-count criterion for a context-free grammar. [Verma–Seidl–Schwentick](https://doi.org/10.1007/11532231_25).

The grammar is fixed once the parameter is fixed. Enumerate all supports satisfying the second condition. For each support put $n_r=1+x_r$ with $x_r$ a nonnegative integer for its selected rules. Every other count is zero. The remaining conditions and terminal tallies give an explicit finite collection of linear equations in nonnegative integers. The manuscript's joining equations for the bulk counts, their two boundary points, and the total production counts are linear as well. Write the endpoint coordinates as $H$ plus nonnegative variables to enforce the high condition.

## Binary carry automata

For each chosen collection of production supports, all conditions are an equation system
$$A x+D y+c=0$$
with a nonnegative integer witness vector $x$, input vector $y$, and a matrix pair and constant fixed by the parameter. Read binary digits of $y$ synchronously from least to most significant. At each digit guess the corresponding bits of $x$. In row $i$, begin with carry $c_i$ and update the carry $r_i$ using
$$r_i'=(r_i+A_i u+D_i v)/2,$$
where $u,v$ are the current guessed and input bits. Require each numerator to be even. Every carry stays in the interval with endpoints $\pm B_i$ for
$$B_i=\max\bigl(|c_i|,\|A_i\|_1+\|D_i\|_1\bigr).$$
This follows by induction from the row bound on the bit contribution. The recurrence telescopes to the asserted equation precisely when the final carry is zero. Finite binary representations padded with zero bits represent every nonnegative integer witness. For input of some shorter bit length, finish in any state from which the all-zero-input transitions can still reach carry zero. The accepting state set is found by backwards graph reachability using the bounded predecessors $2r_i'-A_i u$. Hence the presence of additional witness bits beyond the input length introduces no unbounded search.

Every transition set, state set and possible production support in this construction is bounded by computable functions of the maximum operation duration. Simulating nondeterministic finite automata by maintaining their reachable state sets uses a bounded amount of work per synchronous input position after preprocessing. Ordinary binary bit extraction takes polynomial time even in the direct Python implementation. Aggregate explicit inputs into a multiplicity vector before evaluation. The same algorithm takes binary multiplicities as input directly.

## Reproduction

Run each command in this directory.

    python3 verify.py
    python3 binary_equations.py
    python3 grammar_counts.py
    python3 one_counter.py
    python3 test_pipeline.py

The exact decision program three_machine_fpt.py takes a JSON file with integer makespan and types fields. The latter contains rows [a, b, c, multiplicity]. Its preprocessing enumerates connected production supports and is intended as a direct implementation of the proof. The finite controls exercise bounded carries on exact equations and grammar plans, the boundary components, and identical-type flow-shop instances.

Run the driver with --z3 or the test pipeline with --mixed for exact mixed-type replay using the installed libz3 C API. This backend replaces support enumeration with a rank for each used nonterminal other than the start. Each must have an incoming dependency from a used production with smaller rank. Reachability implies these inequalities by choosing shortest-path ranks. Conversely backwards rank descent leads from each used nonterminal to the start. The backend checks the same balance, tally, and high-endpoint equations. Its solver is separate from the bounded-carry runtime proof. The mixed replay checks four pairs of exact optimum thresholds against permutation enumeration and exercises each of the three path decomposition branches. Use --extended to include eight additional mixed instances.

The example input example.json has optimum 7. The job type order is (1,2,1), (2,1,2), (1,2,1). Run python3 three_machine_fpt.py example.json --z3 to check it.
