# Pinned third-party sources

[Reproduction guide](../REPRODUCE.md) · [Lake manifest](../../lake-manifest.json) · [Pack manifest](sources.json) · [Restore script](../scripts/restore.py)

The nine projects below supply the third-party dependency graph of Mathlib v4.33.1 and this development. The [source directory](source/) contains one standard Git pack per package. Together they contain approximately 29.9 MiB. The Lean compiler and Elan must be installed separately.

| Project at pinned source | Commit | Upstream license |
| --- | --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) | `0df444a360eaa60ab8c11dca51a86af692955474` | [Apache-2.0](licenses/mathlib.txt) |
| [plausible](https://github.com/leanprover-community/plausible/tree/b7eb3304aeae834b12dda98993a37f6a41f6f0bb) | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | [Apache-2.0](licenses/plausible.txt) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/5f4d51b81cbd3f6b32b156bfad9056621a040404) | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | [Apache-2.0](licenses/LeanSearchClient.txt) |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/16f02aa7642864af59f1ff0e384a015994db9118) | `16f02aa7642864af59f1ff0e384a015994db9118` | [Apache-2.0](licenses/importGraph.txt) |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/4be2e3d5087eeb272cf5a8853b8f9dd025ef5957) | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | [Apache-2.0](licenses/proofwidgets.txt) |
| [aesop](https://github.com/leanprover-community/aesop/tree/3448c0bcc5ce01b2d1546e483ec3620e32df3d0e) | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | [Apache-2.0](licenses/aesop.txt) |
| [Qq](https://github.com/leanprover-community/quote4/tree/92c15be17b7caf78c2ad767ec40f89052d908d81) | `92c15be17b7caf78c2ad767ec40f89052d908d81` | [Apache-2.0](licenses/Qq.txt) |
| [batteries](https://github.com/leanprover-community/batteries/tree/4488d40d070b9700d4d5a6aa342f0d40c31b2a2d) | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | [Apache-2.0](licenses/batteries.txt) |
| [Cli](https://github.com/leanprover/lean4-cli/tree/6130a47896ce867c6a4a55373441e59e565bad0f) | `6130a47896ce867c6a4a55373441e59e565bad0f` | [MIT](licenses/Cli.txt) |

These are original, unmodified upstream Git objects. Each pack contains its single pinned commit and complete file tree. The previous commit history, machine-specific Git configuration, dependency build directories and Lean object caches are omitted. The [licenses](licenses/) are byte copies of the corresponding upstream root license files. Additional notices in upstream source trees are preserved. The repository's [rights notice](../../LICENSE) applies separately to project materials.

## Restore and inspect

Run in the repository root with the pinned Lean release already available.

~~~sh
python3 -B Hoffman_Lean4/scripts/restore.py --check-only
python3 -B Hoffman_Lean4/scripts/restore.py
git -C .lake/packages/mathlib rev-parse HEAD
lake --no-cache build
~~~

The first command verifies the manifest, URLs, revisions, lengths and SHA-256 digests without installing anything. The second prepares shallow detached checkouts under `.lake/packages`. The script imports the packs with `git index-pack`, performs `git fsck` and verifies each commit, tree ID, origin, clean tracked files and license. It installs the set together after validation. If the directory is populated, it checks existing packages in place and leaves their contents alone. A partial or modified checkout should be kept separately for inspection.

Upstream URLs are stored in the **dependency** checkouts to match Lake's lock. Restoration does not contact them. The script restricts Git to local file transports. A Linux run in a separate network namespace was used to test the complete [offline command](../REPRODUCE.md). Third-party sources retain their own licensing, including the original copyright notices in the checked-out files.
