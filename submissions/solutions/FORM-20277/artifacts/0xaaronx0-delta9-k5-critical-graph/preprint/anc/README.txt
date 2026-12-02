Ancillary files for "A 5-gamma_t-critical graph of order Delta(G)+5 with Delta(G)=9
and minimum degree two".

Python 3 (standard library only; tested with Python 3.13) and a C compiler (tested with GCC 13).
The optional sat_search.py also needs PySAT (pip install python-sat).
Run all commands from this directory.

  found_graphs.txt   edge lists of G14 (k=5, Delta=9), G12 (k=5, Delta=7), G16 (k=7, Delta=9)
                     and G18 = G14 o C5 (k=7, Delta=11); read by verify2.py
  verify2.py         main checker (two exact gamma_t methods, witnesses for every G-v,
                     positive/negative controls)     python3 verify2.py   -> verify2.out
  chk.py             independent brute-force checker  python3 chk.py      -> chk.out
  trivial.py         examples showing why delta>=2 matters (needs verify2.py)
                                                      python3 trivial.py  -> trivial.out
  structsearch.py    exhaustive structured search (needs verify2.py)
                                                      python3 structsearch.py k Delta -> structsearch.out
  ss.c               independent exhaustive search in C
                     cc -O2 -o ss ss.c ; ./ss k Delta                     -> ss.out
                     ALL=1 ./ss 5 7 | grep '^sol' > sols57.txt
  iso57.py           checks that all solutions in sols57.txt are isomorphic to G12
                                                      python3 iso57.py sols57.txt -> iso57.out
  sat_search.py      the SAT search that found G14 and G16 (needs PySAT; we used python-sat
                     1.9.dev25 with CaDiCaL 1.5.3; other versions may return other graphs)
                                                      python3 sat_search.py 5 9    -> sat_5_9.out
                                                      python3 sat_search.py 7 9 1  -> sat_7_9.out
                     No claim of the note depends on this script; G14 and G16 are verified
                     by verify2.py and chk.py.

structsearch.out and ss.out contain the runs for
(k,Delta) = (3,3),(3,4),(3,5),(3,7),(5,4),(5,5),(5,6),(5,7),(7,6),(7,7) and
(3,3),(3,4),(3,5),(3,7),(5,4),(5,5),(5,7),(7,7) respectively.
The non-existence of a (5,5) graph is proved by hand in the note (Theorem 5.3); the searches
confirm it. The non-existence result for (7,7) is an uncertified computer result.
