# A generator of map tiles as mathematics

The occasion is [Cosmotiler](https://github.com/yuiseki/cosmotiler), which turns OpenStreetMap
data into an archive of vector tiles. What follows is a model of such a program. Nothing is proved
about the program itself.

## The pipeline as a composition

| Step | As a map | Divides over | Theorem |
|---|---|---|---|
| Read features in blocks | a list `L` of lists | | |
| Cut features at tile edges, for every zoom | `cut : feature → list of (key, piece)`, extended by concatenation | features | `pieces_flatten` |
| Number the attributes | list of first occurrences | parts, and hashes | `firstSeen_append`, `isFirst_iff_shard` |
| Put the pieces into buckets of tiles | filter by `bucket key` | blocks and buckets | `part_append`, `archive_of_buckets` |
| Read a bucket back | decode a row of records | any cuts between records | `decode_flatten` |
| Group by tile | stable sort by key | buckets that follow the order of the keys | `sort_eq_flatMap` |
| Join near areas in a tile | grow, unite, shrink | areas when growing, separate parts when shrinking | `grow_iUnion`, `shrink_iUnion` |
| Encode and compress a tile | an arbitrary function of its key and pieces | tiles | `archive_of_buckets` |
| Store equal contents once | first occurrences, offsets by a scan of sizes | parts, and hashes | `offset_eq` |
| Write tiles in order | sort by key | ranges of keys | `sort_eq_flatMap` |

`archive_of_buckets` puts the steps together: whatever the blocks, the buckets and the order in
which tiles are finished, the sorted result is the same.

## What the theorem asks for

- The pieces of a tile keep the order of the features. Blocks may arrive in any order only if they
  carry their numbers (`flatMap_sortBy_number`).
- The content of a tile depends on its key and its pieces alone. An order by numbers that were
  given out in a bucket breaks this (`Examples.number_order_depends`). An order by first
  appearance in the tile keeps it.
- Attributes may be numbered in any way, as long as the numbers lead to the same values and a
  tile orders by the values or by their first appearance (`firstSeen_lookup`).

## How long it can take

With `N` workers, a stage takes at least as long as

1. all its work divided by `N` (`average_le`),
2. its longest indivisible job (`job_le`),
3. everything that one worker has to do alone (`chain_le`).

If whoever is free takes the next job, the first two bounds together are enough
(`greedy_le`). So the question to ask of each stage is which of the three is the largest. Only
the first becomes smaller with more workers. The third disappears where a step is one of the maps
above and is still done by one worker.

Memory is left out. In particular the cost of allocating it, which several workers pay at the same
time, can outweigh what is gained.
