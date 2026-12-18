# Small-wind thresholds change the eligible fleet

The article reports that there is no agreed definition of a small wind turbine and lists several. One is a rotor swept-area ceiling of 200 square metres in the IEC standard and the AWEA 9.1-2009 certification standard. Another is a draft ACP 101-1 definition based on peak power, with 150 kW or less as small and up to 1 kW as micro. A third is a Brazilian category for power stations of one or many turbines whose total rated capacity is below 100 kW. Because the source gives these as different quantities with different inequality forms, the comparator and the unit being classified are material to any count of small machines.

The calculation shows that the same hypothetical hardware can change label between two of these definitions, including at the boundaries and when turbines are grouped into a station. It does not estimate any real fleet, does not address the area-based criterion, and treats rated capacity and peak power as equal by stated assumption. The original output for 1, 90, 120 and 160 kW is preserved, with 120 kW still the only one of those four that switches.

## Reproduce

Run with Python 3.

```python
# HYPOTHETICAL ratings in kW; not data from the paper.
# Synthetic assumption: rated capacity is treated as equal to peak power.
ACP_SMALL_MAX_KW = 150      # draft ACP 101-1: peak power of 150 kW or less, per turbine
ACP_MICRO_MAX_KW = 1        # draft ACP 101-1: microturbine, peak power up to 1 kW
BRAZIL_STATION_LT_KW = 100  # Brazil: station total rated capacity below 100 kW (strict)
stations = {'A': [1], 'B': [90], 'C': [100], 'D': [120], 'E': [150], 'F': [160], 'G': [60, 60]}
for name, kw in stations.items():
    acp_small = all(p <= ACP_SMALL_MAX_KW for p in kw)
    acp_micro = all(p <= ACP_MICRO_MAX_KW for p in kw)
    brazil_small = sum(kw) < BRAZIL_STATION_LT_KW
    print(name, kw, 'ACP_small', acp_small, 'ACP_micro', acp_micro, 'Brazil_station_small', brazil_small, 'differs', acp_small != brazil_small)
```

Output:

```text
A [1] ACP_small True ACP_micro True Brazil_station_small True differs False
B [90] ACP_small True ACP_micro False Brazil_station_small True differs False
C [100] ACP_small True ACP_micro False Brazil_station_small False differs True
D [120] ACP_small True ACP_micro False Brazil_station_small False differs True
E [150] ACP_small True ACP_micro False Brazil_station_small False differs True
F [160] ACP_small False ACP_micro False Brazil_station_small False differs False
G [60, 60] ACP_small True ACP_micro False Brazil_station_small False differs True
```

[Current status and grand challenges for small wind turbine technology](https://doi.org/10.5194/wes-7-2003-2022) · [Accessible full text](https://wes.copernicus.org/preprints/wes-2022-34/wes-2022-34.pdf)
