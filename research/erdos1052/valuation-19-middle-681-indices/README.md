# Two physical cutoffs leave 681 possible charge indices

Every valuation-nineteen 1783 configuration satisfying the integer balance and the two Euler windows has its index in `K19MiddleCombined.retained`. The formal statement is `K19MiddleCombined.physical_index_among_681`. Lean verifies that the list has exactly 681 entries.

The 10¹¹ screen removes 372 of the original 1,095 indices. The 10¹³ screen removes another 42. These exclusions trace back to complete ranges in the shared key table and checked disjoint Euler-fibre placements. This leaves 681 possible indices from the original 1,095, including all 21 separately registered fine indices. The theorem `K19MiddleCombined.registered_from_660` reduces the exact registered H2 child to the other 660 explicit charge indices.

Research by @tctx with AI assistance. Original OMA author credits are retained in the imported sources. All 729 Lean sources have SHA256 hashes in the manifest. From this directory in a checkout of this scout commit, use Lean 4.33.1 and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```
