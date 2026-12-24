# The object named in Wood’s sustainability question changes which transition passes the test

Wood’s author-posted list prints all twenty questions. The grid has five subjects (object, reason, agent, beneficiary and method), two modes (current or ought) and two polarities. The published example describes whale oil used for lighting and lubrication, and a shift from sustaining whale-oil reserves to sustaining resources for future needs.

Use lighting as one explicitly delimited service in the article’s example. Score a constructed transition on two separately recorded conditions: whale oil is still in use for lighting and lighting remains available. Replacing all whale-oil lamps while preserving lighting scores 0 on the first and 1 on the second. Ending the use of whale oil and losing lighting scores 0 on both. The same commodity response therefore cannot classify whether the service was sustained. Recording the object before asking about method makes the two otherwise conflated transitions distinguishable.

Both transitions are constructed acceptance tests. The historical passage motivates which objects to compare; it does not report lighting coverage under either transition. The twenty prompts do not measure that coverage or rank technologies.

Run `python3 verify.py` in this directory. The reproducible output is

```text
replacement (0, 1)
service loss (0, 0)
```

[Source 1](https://exchanges.warwick.ac.uk/index.php/exchanges/article/download/1747/1637) · [Source 2](https://figshare.com/articles/preprint/20_Open_Questions_to_Prompt_and_Perpetuate_Sustainability_Culture_/29333606) · [Source 3](https://doi.org/10.31273/eirj.v13i1.1747)
