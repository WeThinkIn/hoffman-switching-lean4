# Source correspondence

[Paper and declaration map](source-correspondence.json) · [Original inventory](OriginalSHA256SUMS) · [Current modules](modules.json) · [Original supplement](../publication/hoffman-journal-lean4.zip) · [Preservation check](../verification/Preservation.json)

The starting point was the standalone `hoffman-journal-lean4.zip` distributed inside the journal submission. For identification, the containing submission ZIP had SHA-256 `9d75c5b46240a9c71ee6f7e279c9296125ae9c0a8f19845b98cf01375c829a8c`. Only the code ZIP is included here. The [source comparison](../scripts/proof_data.py) binds that ZIP to SHA-256 `3bad177a6c4e623e6c6a34f2cce5afe6c5838f276ac9e33b786231df8d273c6a` and checks each of the 79 entries of its internal inventory.

## Location of the original files

Paths on the left are relative to the archive directory `hoffman-supplement/`. The repository exposes 76 entries byte for byte, including every original Lean file. The remaining three files are available unchanged inside that ZIP.

| Archive content | Count | Location in this repository |
| --- | ---: | --- |
| `Lean/*.lean` | 55 | [Original library](../Lean/) including [GoalRoot](../Lean/GoalRoot.lean) |
| `HoffmanRoots.lean` and eight proof clients in `examples/` | 9 | [Root statement](../HoffmanRoots.lean) and [applications](../examples/) |
| `AllProofs.lean` | 1 | [Joint import](../AllProofs.lean) |
| `Audit.lean` and `CheckModules.lean` | 2 | [Signature probes](../Audit.lean) and [core inspection](../CheckModules.lean) |
| `Select.lean`, `IndexedExample.lean` and `examples/BoundParts.lean` | 3 | [CLI](../Select.lean), [indexed input](../IndexedExample.lean), [small integer checks](../examples/BoundParts.lean) |
| `cycle.py`, `threshold.py` and `examples/cycle5.json` | 3 | [Cycle](../cycle.py), [threshold](../threshold.py), [input](../examples/cycle5.json) |
| `PROOFS.md` | 1 | [Original proof guide](../PROOFS.md) |
| `lean-toolchain` and `lake-manifest.json` | 2 | [Toolchain](../../lean-toolchain) and [Lake lock](../../lake-manifest.json) at the repository root |
| `README.md`, `lakefile.toml` and `verify.py` | 3 | Kept in the [original ZIP](../publication/hoffman-journal-lean4.zip) for independent reproduction |

The archive contains one additional file, `SHA256SUMS` itself. [OriginalSHA256SUMS](OriginalSHA256SUMS) copies it unchanged. The repository's [Lake configuration](../../lakefile.toml) places all original modules and the review edition in one workspace. Where an original source comment uses a path such as `HoffmanRoots.lean`, prepend `Hoffman_Lean4/` when running from this repository's root.

## Reading the metadata

[formalization.yaml](../../formalization.yaml) describes the subject classifications, sources, use of AI tools, scope and differences in proof organization. [source-correspondence.json](source-correspondence.json) records the DOI and both byline and record order, the precise software inputs, 16 principal Lean statements with source ranges, and the verification entry points. All its local paths are relative to the repository root. The [full theorem index](../THEOREM_INDEX.md) covers the other selected results.

## Module inventory

[modules.json](modules.json) gives one module name, group, source path and list of audited theorem names per mathematical module. These names are used by [the inspector](../scripts/Inspect.lean), [the definition traversal](../Review/scripts/definition_closure.lean) and [the rebuild comparison](../scripts/rebuild_baseline.py). The import closures rooted at `GoalRoot`, `AllProofs` and `ReviewRoot` contain 55, 65 and 78 project modules respectively. The five additional original Lean files are executable clients or checks, outside those import closures.

[The review edition](../Review/README.md) adds mathematical interfaces in a separate namespace. Each of its public theorems has a corresponding axiom query. The [guide table](../Review/metadata/guide.tsv) maps the 150 selected statements to descriptions. Source ranges and checked theorem references are extracted from Lean. No generated file is an input to the mathematical proofs.
