# LeanParallelAlgorithms

Why sequential work can be cut into pieces and done at the same time, in Lean 4 and Mathlib.
All results are known mathematics or elementary consequences of it.

The common idea is to turn data into maps. Reading a text from left to right composes one map
per symbol, composition is associative, and so the text may be cut anywhere. This is how
[pleasant](https://github.com/friendlymatthew/pleasant) finds strings in JSON and
[gpucc](https://github.com/kklemon/gpucc) finds comments in C on a GPU; both are the occasion for
this library.

## What is proved

| Topic | Result | Name |
|---|---|---|
| Scan in chunks | Reduce each chunk, scan the reductions, start each chunk with its entry | `exclScan_flatten` |
| Scan along a tree | Every bracketing gives the same reduction and the same scan | `Tree.value_eq`, `Tree.scan_eq` |
| Rounds | `⌈log₂ n⌉` rounds are enough and necessary for a tree | `Tree.exists_tree`, `Tree.length_le` |
| When it is possible | A function computable from the left and from the right can be combined from two parts (third homomorphism theorem) | `combine_of_folds` |
| Automata | The state before each symbol, and at the start of each chunk, is a scan of maps | `getElem_states`, `getElem_entry` |
| Repeated symbols | A run that acts by one idempotent map acts like one symbol | `foldl_of_idempotent` |
| Every monoid is a monoid of maps | Cayley | `cayley` |
| Maps in a machine word | Composition computed on packed tables, with shifts and masks | `packComp_pack`, `digit_eq_shift`, `or_shift` |
| Brackets | Pairs "closing, opening" are maps of the stack height | `Unmatched.act_mul`, `Unmatched.act_injective` |
| Balanced words | The product is `1` exactly for Dyck words | `prod_eq_one_iff` |
| Nearest earlier match | Going up and down through block summaries finds exactly the nearest match, if the test turns products into "or" | `search_eq_some_iff`, `search_eq_none_iff` |
| Compaction | A kept element goes to the number of kept ones before it | `getElem_filter`, `offsets_eq` |
| Outputs of different sizes | Each element writes at the number of outputs before it | `getElem_flatMap` |
| Removing repetitions | Empty places and repetitions removed, every place deciding for itself | `flagged_eq_destutter` |
| Radix sort | It sorts and is stable | `pairwise_radix`, `radix_perm` |
| Partners of brackets | After a stable sort by depth, partners are neighbours, and only they | `adjacent_iff_partner` |
| Partners in broken input | Even if the word is not balanced, no false partners | `partner_of_sortKey` |
| Parents | The nearest earlier position of smaller depth is the enclosing bracket | `isPrev_iff_parent` |
| Numbering values | The table "each new value gets the next number" combines from parts, associatively; each place decides for itself whether it is a first one, and a scan gives numbers and offsets | `firstSeen_append`, `join_assoc`, `firstSeen_flatten`, `idxOf_firstSeen`, `offset_eq` |
| Numbers do not matter | References through any numbering, even with several numbers for a value, give the same table in the end | `firstSeen_lookup` |
| Grouping by key | A list sorted by key is known from its parts; a stable sort can be done in buckets | `eq_of_parts`, `sort_eq_flatMap` |
| Tile pipeline | Cut, group by tile, make, sort: the archive does not depend on blocks, buckets or the order in which tiles are finished | `archive_of_buckets`, `flatMap_sortBy_number` |
| Records of different sizes | A file cut between records decodes in parts; sizes alone tell where records begin | `decode_flatten`, `starts_eq` |
| Growing and shrinking areas | Growing respects unions; shrinking does so for closed parts that do not meet, if the shape is connected, and not otherwise | `grow_iUnion`, `shrink_iUnion`, `shrink_union_ne` |
| Independent jobs | No schedule beats the average load, the longest job or the work of one busy worker; taking the next job when free is at most `1 - 1/N` of the longest job worse than the average (Graham) | `average_le`, `job_le`, `chain_le`, `greedy_le` |
| Amdahl's law | However the divisible work is distributed, the speedup is at most `1 / (s + (1 - s) / N)`, which stays below its limit `1 / s` | `speedup_le_amdahl`, `amdahl_lt_limit`, `tendsto_amdahl` |
| Replacing one stage | A stage with the fraction `f` of the time gives less than `1 / (1 - f)`, and a gain only if it becomes faster itself | `stage_lt`, `one_lt_stage_iff` |
| Gustafson's law | If the problem grows with the processors, the speedup is `s + (1 - s) N`, without bound | `gustafson_eq`, `tendsto_gustafson` |
| How they fit together | The same law with `s` measured in different runs; for one fixed `s`, the two ends of a family | `gustafson_eq_amdahl`, `scaled_one`, `scaled_self`, `scaled_mono` |

`Examples.lean` has the two automata. Of the 27 maps of the three states for JSON strings exactly
17 occur (`quoteMap_mem`, `quoteMap_card`). It also shows that `adjacent_iff_partner` fails for
words in which a depth is negative (`outer_partner_lost`).

[docs/tile-pipeline.md](docs/tile-pipeline.md) describes a generator of map tiles in these terms.

## What is not claimed

- Nothing is proved about the programs named above, only about the mathematics they use. The
  automata in the examples are written down by hand.
- Numbers are exact. Addition of floating-point numbers is not associative, so its scans depend
  on the bracketing.
- Time is counted in rounds of independent products. Memory, communication and the number of
  processors are left out.
- The laws of Amdahl and Gustafson are about a program with one serial and one perfectly divisible
  part. Costs of communication are left out, and so are effects such as larger caches.
- Brackets are of one kind. With several kinds the partners by depth still have to be compared.
- The search reads block summaries of a sequence without end; a finite one is continued
  arbitrarily. That it reads only blocks before the position is not stated as a theorem.

## Build

```
lake exe cache get
lake build
scripts/audit.sh
```

`lake build` also checks that no theorem uses axioms beyond the usual three of Lean; the script
looks for unfinished proofs in the source.
