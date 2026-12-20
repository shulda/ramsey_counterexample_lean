# Maintaining the companion

The canonical pages are Markdown templates under [docs/wiki-src](https://github.com/shulda/ramsey_counterexample_lean/tree/main/docs/wiki-src). Each line of [the catalogue](https://github.com/shulda/ramsey_counterexample_lean/blob/main/docs/catalogue.txt) records a displayed paper reference, a stable key, its mathematical content and a list of Lean names relative to `TwoTrees`. The paper’s numbered results use its LaTeX labels.

After editing the templates, catalogue or Lean sources, run

```sh
python3 tools/wiki_docs.py render
python3 tools/wiki_docs.py check
./verify.sh
```

Commit the generated Markdown mirror, `docs/theorem-map.json` and `docs/CheckTheoremMap.lean` together with the edits. The mirror has relative links for offline reading. Live pages link to the companion’s GitHub Wiki. The [publication workflow](https://github.com/shulda/ramsey_counterexample_lean/actions/workflows/wiki.yml) runs after successful main-branch verification and can be dispatched manually. It also synchronizes after a Wiki page is saved. Edit the source templates to make persistent changes to managed pages.

If a newly created GitHub repository has no Wiki Git repository, saving its first Home page initializes it. The workflow copies the generated pages, preserves unrelated pages and reads the Wiki back to compare the published files.

## Permanent paper links

The Wiki follows the main branch. For a manuscript, select a successful CI revision, read `file`, `start` and `end` from the index **for those exact sources**, and use a URL of the form `blob/COMMIT/FILE#LSTART-LEND`. This keeps printed links stable after refactors. The [original verified build](https://github.com/shulda/ramsey_counterexample_lean/actions/runs/50612853901) corresponds to [the proof snapshot](https://github.com/shulda/ramsey_counterexample_lean/tree/cdb008f534485e2a537b6e057f8bb3818d2656ca).
