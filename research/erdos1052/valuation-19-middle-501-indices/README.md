# Two stronger cuts leave 501 charge indices

The Lean theorem `K19Middle501.physical_among_501` restricts every physical 1783 configuration in the valuation-nineteen branch to 501 positive integer charge indices. The companion `K19Middle501.registered_from_480` reduces the exact H2 statement to 480 explicit indices, after using the child’s exclusion of 21 fine indices.

Nine compulsory placements at the 10¹¹ cutoff exclude 535 full key ranges and 541 candidate indices. Twelve placements at the 10¹³ cutoff exclude 53 other full ranges and 53 distinct indices. Together they remove 594 of the 1,095 original candidates. Compared with the 681-index predecessor, this step verifies 180 additional removals and all 501 retained entries.

Research by @tctx with AI assistance. Upstream author credits remain in the original OMA modules. The manifest records 761 Lean sources. From this directory in a checkout of the scout commit, replay using Lean 4.33.1 and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```
