# Room-name sensitivity in a bounded text-navigation task

Run `python audit.py` with the standard library to replay every response and verify all eight optimal routes using BFS. To regenerate, install requirements.txt under CPython 3.11 on CPU and run `python games.py`. The model commit, room names, raw outputs, maps and moves are archived in results.json. Research run: https://github.com/SkyMason/unsolved-science/actions/runs/46592686969 . Results SHA-256: 46f009930fd39401f0debca8be9e6ac54e4580d4604c71b7a9531dfb548cb4fb.

For each fixed seed the program generates a connected nine-room grid maze and selects an ordered start/goal pair at distance 3–5. The agent sees the complete labeled map plus its current room at every turn. Each decision is greedy, stateless and limited to six new tokens. The action parser accepts a leading compass command. A malformed or illegal move consumes a turn and keeps the player in place. The budget is twice the optimal route length plus two moves. The two label sets use the same room permutation and the same action ordering. This is a custom navigation task with a fully visible map.

Excess steps among successful runs are undefined in this sample. These eight map pairs, one model and one controller do not identify whether renaming changes performance in stronger agents.
