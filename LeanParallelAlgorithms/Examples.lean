/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanParallelAlgorithms

/-!
# Worked examples

* The automaton that tells whether a byte of JSON is inside a string, as in the JSON example
  of `pleasant`: of the 27 maps of its three states exactly 17 occur.
* The automaton for comments and literals of C with nine states, as in `gpucc`: its maps
  packed into 36 bits.
* Brackets: the words where cutting depths off at zero loses a pair.
-/

namespace ParallelAlgorithms.Examples

/-! ### Strings in JSON -/

/-- The kinds of bytes that matter. -/
inductive Byte | quote | escape | other
deriving DecidableEq

/-- States: `0` outside, `1` inside, `2` right after a backslash inside. -/
def quoteStep : Fin 3 → Byte → Fin 3
  | 0, .quote => 1
  | 0, _ => 0
  | 1, .quote => 0
  | 1, .escape => 2
  | 1, .other => 1
  | 2, _ => 1

/-- The map of a word. -/
def quoteMap (w : List Byte) : Fin 3 → Fin 3 := fun s => w.foldl quoteStep s

/-- Shortest words for all maps that occur. -/
def quoteWords : List (List Byte) :=
  [[], [.quote], [.escape], [.other], [.quote, .quote], [.quote, .escape], [.escape, .quote],
   [.other, .quote], [.other, .escape], [.quote, .quote, .escape], [.quote, .escape, .quote],
   [.escape, .quote, .quote], [.escape, .quote, .escape], [.other, .quote, .escape], [.quote,
   .escape, .quote, .quote], [.quote, .escape, .quote, .escape], [.escape, .quote, .quote,
   .escape]]

theorem quoteMap_closed : ∀ w ∈ quoteWords, ∀ b : Byte, ∃ w' ∈ quoteWords,
    quoteMap (w ++ [b]) = quoteMap w' := by
  intro w hw b
  cases b <;> revert w <;> decide

/-- Every text acts like one of these words, … -/
theorem quoteMap_mem (w : List Byte) : ∃ w' ∈ quoteWords, quoteMap w = quoteMap w' := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by decide, rfl⟩
  | append_singleton w b ih =>
    obtain ⟨v, hv, h⟩ := ih
    obtain ⟨v', hv', h'⟩ := quoteMap_closed v hv b
    refine ⟨v', hv', h' ▸ ?_⟩
    funext s
    have := congrFun h s
    simp only [quoteMap, List.foldl_append] at this ⊢
    rw [this]

/-- … and they are 17 different maps. -/
theorem quoteMap_card : (quoteWords.map quoteMap).Nodup ∧ quoteWords.length = 17 := by decide

/-! ### Comments and literals in C -/

/-- States: `0` code, `1` line comment, `2` block comment, `3` string, `4` string after a
backslash, `5` character, `6` character after a backslash, `7` after `/` in code, `8` after
`*` in a block comment.  This is the map of a byte without special meaning. -/
def plain : ℕ → ℕ := fun s => [0, 1, 2, 3, 3, 5, 5, 0, 2].getD s 0

/-- The map of `/`. -/
def slash : ℕ → ℕ := fun s => [7, 1, 2, 3, 3, 5, 5, 1, 0].getD s 0

/-- A run of plain bytes acts like a single one, … -/
theorem plain_idempotent : ∀ s < 9, plain (plain s) = plain s := by decide

/-- … but not like no byte at all: `/ /` does not start a comment. -/
theorem plain_ne_id : plain 7 ≠ 7 ∧ slash (slash 0) = 1 ∧ slash (plain (slash 0)) = 7 := by decide

/-- The identity as a packed table. -/
theorem pack_id : pack (2 ^ 4) 9 id = 0x876543210 := by decide

/-- `//` composed in packed form. -/
theorem pack_slash_slash :
    packComp (2 ^ 4) 9 (pack (2 ^ 4) 9 slash) (pack (2 ^ 4) 9 slash) =
      pack (2 ^ 4) 9 (slash ∘ slash) :=
  packComp_pack (by norm_num) (by decide) (by decide)

/-- Nine states with four bits each fit into 36 bits. -/
theorem pack_lt_36 (f : ℕ → ℕ) (hf : ∀ i < 9, f i < 9) : pack (2 ^ 4) 9 f < 2 ^ 36 := by
  have := pack_lt (B := 2 ^ 4) (n := 9) (by norm_num) fun i hi => (hf i hi).trans (by norm_num)
  rwa [← pow_mul] at this

/-! ### Brackets -/

open DyckStep

/-- `)(` has as many opening as closing brackets, but it is not balanced. -/
theorem not_balanced : ¬ ∃ p : DyckWord, p.toList = [D, U] := by
  rw [← prod_eq_one_iff]; decide

/-- In `){{}}`, written with one kind of brackets, the outer pair belongs together … -/
theorem outer_partner : Partner [D, U, U, D, D] 1 4 := by
  refine ⟨by norm_num, rfl, rfl, by decide, fun k h1 h2 => ?_⟩
  interval_cases k <;> decide

/-- … but with depths cut off at `0` all keys are equal and only the inner pair is found.
So `adjacent_iff_partner` needs the depths not to be negative. -/
theorem outer_partner_lost :
    radix (sortKey [D, U, U, D, D]) 1 (List.range 5) = [0, 1, 2, 3, 4] ∧
      ¬ [1, 4] <:+: [0, 1, 2, 3, 4] := by decide

/-- The smallest value of a block decides whether the block contains a smaller value than
`x`. -/
theorem min_law (x a b : ℕ) : decide (min a b < x) = (decide (a < x) || decide (b < x)) := by
  simp [min_lt_iff]

/-! ### Speedups -/

/-- A serial part of 5 % and 100 processors: Amdahl gives less than 17 (and never 20, whatever
the number of processors), Gustafson 95.05. -/
theorem five_percent : 16.8 < amdahl 0.05 100 ∧ amdahl 0.05 100 < 16.9 ∧
    gustafson 0.05 100 = 95.05 := by norm_num [amdahl, gustafson]

/-- A stage with 9.15 % of the time: the whole gains less than 10.1 %, however fast the stage
becomes, and loses more than 4 % if the stage runs at 0.64 times its speed. -/
theorem nine_percent : (∀ k : ℝ, 0 < k → stage 0.0915 k < 1.101) ∧ stage 0.0915 0.64 < 0.96 :=
  ⟨fun _ hk => (stage_lt (by norm_num) (by norm_num) hk).trans (by norm_num),
    by norm_num [stage]⟩

/-! ### Numbers of a bucket -/

/-- Tile `0` has the value `b`, tile `1` has `a` and then `b`.  In a table for both tiles `b`
comes before `a`, in a table for tile `1` alone after it.  So an order by number inside a tile
depends on which tiles share the table. -/
theorem number_order_depends :
    let l := [(0, 'b'), (1, 'a'), (1, 'b')]
    firstSeen (l.map Prod.snd) = ['b', 'a'] ∧
      firstSeen ((part Prod.fst 1 l).map Prod.snd) = ['a', 'b'] := by decide

/-- Four workers, a job of length 4 and four of length 1: whoever is free takes the next job.
The bound allows 5 and the longest job alone needs 4. -/
theorem longest_job : (4 + 4 * 1) / 4 + (1 - 1 / 4) * 4 = (5 : ℝ) := by norm_num

end ParallelAlgorithms.Examples
