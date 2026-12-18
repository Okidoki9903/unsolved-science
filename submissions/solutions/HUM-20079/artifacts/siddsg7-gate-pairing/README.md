# The gate numeral and the letter-pair list in Sefer Yeṣirah

The Vatican long recension gives **221** at two separate places in its prose, then writes out a letter-pair list. A list in an early Oxford witness, as transcribed in Bar-Asher's critical apparatus, contains **318 pair slots**, of which **216** are distinct unordered pairs of different letters. Four complete Vatican groups match the later part of the Oxford list in their precise letter order. The numerical formula, its position in the prose, and the transmitted list therefore need separate witness-level coding in any study that uses the work's combinatorics as a dating or provenance clue.

## Witnesses and locations

| Witness | Wheel sentence | Successful pairing sentence | Evidence for a pair list |
| --- | --- | --- | --- |
| Cambridge joined Genizah roll, Bar-Asher siglum ק | No gate numeral at this position, p. 315 lines 44–45 | 221, p. 318 line 104 | The long enumerated variant in the apparatus to line 104 is attributed to ת, the Oxford witness |
| Oxford, Bodleian Library, MS heb. f. 48, fols. 36r–43v, Bar-Asher siglum ת | Outside this comparison | The critical apparatus is used here to locate the list | List in the apparatus to p. 318 line 104. The witness key is p. 312 and the manuscript description is p. 255 |
| Vatican, Vat. ebr. 299 | 221, fol. 67r line 4 | 221, fol. 67r lines 9–10 | Begins in fol. 67r line 12 after the passage about air and continues through fol. 67v line 1. See the four group anchors below |
| Paris, BnF Hébreu 763, short recension | 231, Bar-Asher p. 293 §18 | 231, Bar-Asher p. 294 §19–20 | The synoptic edition is used here for the two prose readings |

The photographed Vatican page starts with the end of the articulation passage. Count the first full line of writing on fol. 67r as line 1 and exclude the folio number and marginal gloss. The numeral in line 4 belongs to the wheel sentence and the numeral split over lines 9–10 belongs to the enumerated pairing formula. The two instances are therefore traceable to different clauses in the same codex. Bar-Asher (pp. 291–294) credits Hayman with the suggestion that the wording migrated into the wheel sentence. The tally below concerns the transmitted list and leaves the proposed direction of textual change open. [Critical edition, pp. 291–294](https://jstudies.huji.ac.il/sites/default/files/jstudies/files/tarbiz_-_8902_-_book.pdf#page=65) · [Vatican fol. 67r](https://digi.vatlib.it/view/MSS_Vat.ebr.299/0147) · [Vatican fol. 67v](https://digi.vatlib.it/view/MSS_Vat.ebr.299/0148)

## Enumeration check

Read Bar-Asher's line-104 apparatus right to left within each printed line. Use its group punctuation, with a division after the first eleven pairs in the initial 44-letter segment where the next group visibly starts. Within each group, count consecutive pairs after removing spacing and converting final letter forms to their base forms. This rule resolves two apparent word-spacing irregularities by maintaining the same two-letter units throughout. The font-specific corrections in `verify.py` were checked against the shapes in a raster rendering of the edition. They repair the PDF's text extraction layer. The script leaves the resulting letter readings as printed.

Of the 29 groups, 28 contain eleven slots and group 7 contains ten. Thirteen groups contain all 22 letters individually. Counting every slot yields 318. Treating reversed pair orderings as the same pair leaves 216 of the 231 possible distinct-letter pairs, with 15 absent. One slot contains the same letter twice. The script checks coverage independently using a pair counter and a triangular bit index. These are measurements of the printed apparatus transcription. [Critical edition, p. 318](https://jstudies.huji.ac.il/sites/default/files/jstudies/files/tarbiz_-_8902_-_book.pdf#page=92)

The starts of Oxford groups 6–11 occur again in exactly the same order at groups 12–17. Within that repeated run, three full Vatican groups align with the second occurrence. A fourth match follows farther down the list. Each match uses all 22 letters in reading order after standardizing final forms.

| Vatican fol. 67r, right-hand group | Oxford group | Initial pair |
| --- | ---: | --- |
| Line 15 | 13 | או |
| Line 16 | 15 | אח |
| Line 17 | 17 | אי |
| Line 19 | 21 | אנ |

These matches show shared letter-pair material across the two witnesses. The Oxford repeated run and the two different placements of the 221 formula show why a count of prose occurrences, pair slots, and distinct pairs would give different evidence. The collation gives controls for comparing recensions before using a pairing feature in a provenance model. The composer's identity, religious affiliation, and place and date of composition remain open. The Oxford tally depends on the critical edition. The four Vatican groups and two Vatican prose numerals were checked directly on the codex images.

Download the institutional issue PDF and run `python3 verify.py tarbiz.pdf` with `pdfplumber` installed. The expected output is in `results.json`. The program verifies the source digest and reproduces the Oxford tally and four full-group matches. [Institutional PDF](https://jstudies.huji.ac.il/sites/default/files/jstudies/files/tarbiz_-_8902_-_book.pdf) · [Catalogued question](https://doi.org/10.1163/1573384x-02704008)
