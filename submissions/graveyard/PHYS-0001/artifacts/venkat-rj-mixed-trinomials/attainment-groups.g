# Export complete multiplication tables, with identity at 0, for independent replay.
if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
DumpGroup := function(n,id)
    local g, els, table;
    g := SmallGroup(n,id);
    Print("{\"order\":",n,",\"id\":",id,",\"abelian\":",IsAbelian(g));
    if not IsAbelian(g) then
        els := Concatenation([One(g)],Filtered(Elements(g),x->x<>One(g)));
        table := List(els,x->List(els,y->Position(els,x*y)-1));
        Print(",\"table\":",table);
    fi;
    Print("}");
end;;
orders := [24,36,48];;
first := true;;
Print("[\n");
for n in orders do
  for id in [1..NumberSmallGroups(n)] do
    if not first then Print(",\n"); fi;
    first := false;;
    DumpGroup(n,id);
  od;
od;
Print("\n]\n");
QUIT;
