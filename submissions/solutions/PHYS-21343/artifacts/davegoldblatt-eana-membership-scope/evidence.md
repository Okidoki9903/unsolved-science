# Counting representation in two EANA steering-group lists

The table gives two columns of steering-group member states, with a superscript footnote marking non-EU countries. In the extracted text the marker is fused onto the country name. The surrounding text states twelve founding countries and twenty-one member states in 2021, which the decoded lists reproduce. Every 2001 entry reappears in 2021, nine names are new, and one retained state changes flag status between the columns.

The inference is limited to the two published lists. The footnote distinguishes EU membership, not geography or type of participation, so the text's split into European and non-European members is checked only as a sum. Nothing is implied about current membership, about countries absent from the table, or about why a flag changed.

## Reproduce

Run with Python 3.

```python
# Table 1, doi:10.1017/S1473550422000362. A trailing 'a' on flagged names is a fused superscript (footnote a: non-EU countries).
g2001 = 'Austria Belgium Denmark France Germany Italy Portugal Spain Sweden Switzerlanda The_Netherlands United_Kingdom'.split()
g2021 = 'Austria Belgium Czechia Denmark Finland France Germany Greece Hungary Italy Japana Malta Poland Portugal Romania Russiaa Spain Sweden Switzerlanda The_Netherlands United_Kingdoma'.split()
FLAGGED = {'Switzerlanda', 'Japana', 'Russiaa', 'United_Kingdoma'}  # explicit list; never strip 'a' blindly
def parse(names):
    return {(n[:-1] if n in FLAGGED else n): (n in FLAGGED) for n in names}
a, b = parse(g2001), parse(g2021)
print('sizes 2001, 2021:', len(a), len(b), '(text states 12 and 21)')
print('added:', len(set(b) - set(a)), sorted(set(b) - set(a)))
print('removed:', sorted(set(a) - set(b)))
print('flagged non-EU 2001, 2021:', sum(a.values()), sum(b.values()), '| unflagged 2021:', len(b) - sum(b.values()))
print('flag status changed:', [n for n in a if a[n] != b[n]])
print('names a blind strip would corrupt:', [n for n in g2021 if n.endswith('a') and n not in FLAGGED])
```

Output:

```text
sizes 2001, 2021: 12 21 (text states 12 and 21)
added: 9 ['Czechia', 'Finland', 'Greece', 'Hungary', 'Japan', 'Malta', 'Poland', 'Romania', 'Russia']
removed: []
flagged non-EU 2001, 2021: 1 4 | unflagged 2021: 17
flag status changed: ['United_Kingdom']
names a blind strip would corrupt: ['Austria', 'Czechia', 'Malta', 'Romania']
```

[Special issue: Open questions and next steps in astrobiology in Europe – celebrating 20 years of EANA](https://doi.org/10.1017/s1473550422000362) · [Accessible full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5209AF5183A757A90135EE841DA3C770/S1473550422000362a.pdf/div-class-title-special-issue-open-questions-and-next-steps-in-astrobiology-in-europe-celebrating-20-years-of-eana-div.pdf)
