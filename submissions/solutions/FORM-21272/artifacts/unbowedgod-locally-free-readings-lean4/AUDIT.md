# FORM-21272 has no checkable statement, and natural readings of its title are inequivalent

## Finding

The record gives a title and a count of citations, but no mathematical statement. The source is a two-page note
(F. Luccio, S. Brunetti, V. Ciriani, E. Lodi, N. Pisanti, *Locally free substitutions are not so free: an open
problem in sequence alignment*, in: P. Ferragina and R. Grossi (eds.), Fun with Algorithms 2004, Edizioni Plus,
Pisa, ISBN 88-8492-150-3, pp. 5-6). No abstract or full text was found at the linked repositories (OpenAlex
W2307820875, air.unimi.it/handle/2434/64113), on an author's publication page, or by search. **The note was not
read**, and nothing here claims what its open problem is.

## Why this matters: the title alone does not fix a problem

Take global alignments with gap cost 1 and consider when a substitution column costs 0 instead of 1.

| reading | rule | optimum for (01, 23) | optimum for (01, 02) |
|---|---|---|---|
| 1 | every substitution is free | 0 | 0 |
| 2 | free if at least one neighbouring column is a match | 2 | 0 |
| 3 | free if both neighbouring columns are matches | 2 | 1 |

All six values are proved in Lean over all alignments. Reading 1 is not even a problem: for all words over every
alphabet, the optimum is ||u| - |v|| (`isLeast_free`). So a submission could choose reading 1, prove a closed
form, and claim the entry.

## Lean

`LocallyFree.lean`: `mem_enum` (the enumeration of alignments is complete), `isLeast_free`, `readings_differ`.
Check with `python tools/lean_check.py <path>/LocallyFree.lean`.

## Scope

The three readings are examples that show the ambiguity. They are not attributed to the authors.
