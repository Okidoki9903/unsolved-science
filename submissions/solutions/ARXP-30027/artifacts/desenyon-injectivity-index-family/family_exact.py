import sys, time
import family as F, injidx as X
for D in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    t = time.time(); A1, A2 = F.family(D)
    i, dims = X.index_exact([A1.tolist(), A2.tolist()], D, D * D + 2)
    print(f"D={D}: exact i(A) = {i} (D^2-D+1 = {D*D-D+1}); dims = {dims}; {time.time()-t:.0f}s", flush=True)
