# Heat recovery changes the membrane-distillation energy denominator

The source describes GOR as an energy-efficiency ratio, usually expressed as mass of water produced per mass of steam supplied, and says reported values for membrane distillation are generally below 1. It lists more heat-recovery stages as one route to a higher GOR and reports one solar configuration in which GOR improved by 34.4%. It defines specific energy consumption separately, as overall energy per cubic metre of pure water. These statements make the GOR-to-thermal-energy link and the 34.4% figure the source-specific content of the test.

The limited inference is that, for an assumed latent heat, thermal demand is inversely proportional to GOR. The reported 34.4% improvement therefore corresponds to a 25.6% reduction in thermal energy per unit of distillate, not 34.4%. The absolute kWh figures rest on an assumed latent heat and a synthetic baseline, exclude pumping electricity, and are not measurements from the source. The other reported GOR change ('up to 132%') is ambiguous in the extracted text and is not used.

## Reproduce

Run with Python 3.

```python
# Thermal energy only; latent heat and density are ASSUMED inputs, baseline GOR is SYNTHETIC
h = 2.3       # MJ/kg (assumed)
rho = 1000.0  # kg/m3 (assumed)
q = lambda gor: rho*h/(3.6*gor)  # kWh thermal per m3 distillate
base = 0.5    # synthetic, within the source's 'generally below 1'
up = 1.344    # source-reported 34.4 % relative GOR improvement
for g in (base, base*up, 1.0): print('GOR', round(g, 3), 'kWh_th/m3', round(q(g), 1))
print('thermal energy reduction for +34.4 % GOR:', round(100*(1 - 1/up), 1), '%')
```

Output:

```text
GOR 0.5 kWh_th/m3 1277.8
GOR 0.672 kWh_th/m3 950.7
GOR 1.0 kWh_th/m3 638.9
thermal energy reduction for +34.4 % GOR: 25.6 %
```

[Grand Challenges in Membrane Distillation for Desalination and Water Recovery](https://doi.org/10.11113/amst.v26n3.249) · [Accessible full text](https://amst.utm.my/index.php/amst/article/download/249/275)
