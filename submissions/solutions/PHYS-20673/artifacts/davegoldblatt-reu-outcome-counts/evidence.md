# Recovering the REU follow-up counts

The authors located all 34 participants. In reported order the categories are industry after undergraduate completion (38.2%), current graduate students (38.2%), completed graduate degrees (8.8%) and still undergraduates (14.7%). Each rounded percentage is compatible with a unique integer. The graduate-enrolled-or-completed count is 16. That is 16/34 overall and 16/29 among participants no longer pursuing undergraduate degrees. Neither fraction estimates an eventual graduate enrollment rate for the five still enrolled.

## Reproduce

Run with Python 3.

```python
n = 34
rates = [38.2, 38.2, 8.8, 14.7]
counts = [[k for k in range(n + 1) if round(100*k/n, 1) == r] for r in rates]
print(counts, round(100*16/34, 1), round(100*16/29, 1))
```

Output:

```text
[[13], [13], [3], [5]] 47.1 55.2
```

[Tracking Student Participants From A REU Site With NAE Grand Challenges As The Common Theme](https://doi.org/10.19030/ajee.v6i2.9507)
