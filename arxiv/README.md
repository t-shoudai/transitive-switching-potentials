# Files for the arXiv submission

This directory keeps the files prepared for submitting the manuscript to arXiv.

| File | Content |
| --- | --- |
| `arxiv_submission.tar.gz` | The source uploaded to arXiv. It contains only `main.tex`, which is identical to [paper/main.tex](../paper/main.tex) of release v1.2.1. |
| `abstract.txt` | The abstract for the arXiv form. The macros `\cD`, `\pl` and `\mi` of the source are written out, since the form does not know them. |
| `metadata.txt` | Title, author, MSC class, category and comments for the arXiv form. |

SHA-256 digests:

```
e7f5b53be02997536a223632cdaee442831b42ad6f16214502db518cdc8eb7d9  main.tex (in the archive, and paper/main.tex)
e7afaeb3112f320155c18f7a9a384f7879a7ce741030141cc9ae86cc5559c2f8  arxiv_submission.tar.gz
```

Unpacking the archive and running `pdflatex main.tex` three times gives a 20-page PDF without undefined references.

The manuscript source in the archive is subject to [LICENSE-PAPER](../LICENSE-PAPER). The version posted on arXiv is distributed by arXiv under the license chosen there.
