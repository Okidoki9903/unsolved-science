from pathlib import Path
s=Path('source/eight.py').read_text()
needle='            for ends,active in matchings:\n'
assert s.count(needle)==1
s=s.replace(needle,'            for slot,(ends,active) in enumerate(matchings,1):\n')
needle='                    idle([q for q in wires if q not in active])\n                circuit.append("TICK")'
assert s.count(needle)==1
s=s.replace(needle,needle+'\n                if slot in (3,5):\n                    idle(wires)\n                    circuit.append("TICK")')
s=s.replace('entangling=sum(len(layers) for _,_,layers in phases)','entangling=sum(len(layers) for _,_,layers in phases)')
s=s.replace('idle_only=12 if scheme=="padded" else 0','idle_only=(12 if scheme=="padded" else 0)+2*len(phases)')
Path('source/padded_eight.py').write_text(s)
s=Path('source/short_decoder.py').read_text().replace('class ShortTerminal:','class PaddedShortTerminal:').replace('ticks=10 if scheme=="parallel" else 20','ticks=12 if scheme=="parallel" else 24')
Path('source/padded_short_decoder.py').write_text(s)
p=Path('compare.py').read_text()
p=p.replace('import eight','import eight\nimport padded_eight\nfrom padded_short_decoder import PaddedShortTerminal')
p=p.replace('{8:eight,10:parallel_circuit}','{12:padded_eight,8:eight,10:parallel_circuit}')
p=p.replace('(ShortTerminal if depth==8 else Terminal)','({8:ShortTerminal,10:Terminal,12:PaddedShortTerminal}[depth])')
p=p.replace('for T in ([1] if a.smoke else [5,6])','for T in [5]').replace('for D in (8,10)','for D in (12,)')
Path('compare_padded.py').write_text(p)
