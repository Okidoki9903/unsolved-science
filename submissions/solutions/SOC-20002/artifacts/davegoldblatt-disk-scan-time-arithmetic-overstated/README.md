# The paper's disk-scan times are about 1.8× too long for its own 100 MB/s rate

Section 2.1 (Managing and Accessing Big Data), citing ref. [14]: sequential hard-disk throughput is given as about 100 MB/s. From that, the text states that 1 TB takes 5 hours and 1 PB takes 5000 hours to scan. These figures support the argument for parallel storage access.

Decimal units: 10^12 B ÷ 10^8 B/s = 10,000 s = 25/9 h ≈ 2.78 h per TB. Times 1000 gives 25000/9 ≈ 2,778 h (≈116 days) per PB, against the stated 5,000 h (≈208 days). Binary units (2^40 B at 100·2^20 B/s) give 16384/5625 ≈ 2.91 h, so the units choice does not explain the gap. For 1 TB to take 5 h, throughput must be 10^12/(5·3600) = 500000000/9 B/s ≈ 55.6 MB/s. The stated times are therefore 9/5 of what the stated rate implies. This matters for sizing. To scan 1 PB in 24 h you need 3125/27 ≈ 116 disks working in parallel at 100 MB/s, but 625/3 ≈ 208 disks at the implied 55.6 MB/s. The paper's qualitative point (sequential scanning of PB data is impractical) stands. Its numbers mix two throughput assumptions.

This checks only the internal arithmetic of the quoted passage. It does not settle whether ref. [14] meant effective throughput (seeks, overhead) of about 55 MB/s, or which hardware the figure describes. Nothing is claimed about 2014 or current disk performance.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `1000000000000/100000000/3600` | `25/9` | `25/9` |
| `(1000000000000/100000000/3600)*1000` | `25000/9` | `25000/9` |
| `1099511627776/(100*1048576)/3600` | `16384/5625` | `16384/5625` |
| `1000000000000/(5*3600)` | `500000000/9` | `500000000/9` |
| `5/(25/9)` | `9/5` | `9/5` |
| `1000000000000000/(100000000*86400)` | `3125/27` | `3125/27` |
| `5000/24` | `625/3` | `625/3` |

### Evidence locations

- Article search phrase “throughput of about 100 Megabytes/s”.
- Article search phrase “scanning 1 Terabyte takes 5 hours”.

[Catalog source](https://doi.org/10.1155/2014/134023) · [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4165507/)
