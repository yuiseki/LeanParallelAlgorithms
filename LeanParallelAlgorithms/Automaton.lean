/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Action.End
import Mathlib.Computability.DFA
import LeanParallelAlgorithms.Scan

/-!
# Automata as scans

A symbol is a map of the states.  Reading a word composes the maps, so the state before
every symbol is a scan, and a chunk can be read without knowing the state it starts in
(Ladner and Fischer; Hillis and Steele).
-/

namespace ParallelAlgorithms

open MulOpposite

variable {α σ : Type*} (step : σ → α → σ)

/-- The map of a symbol.  The opposite monoid is used because the earlier symbol stands on
the left and acts first. -/
def trans (x : α) : (Function.End σ)ᵐᵒᵖ := op (fun s => step s x)

/-- The product of the maps is the map of the word. -/
theorem unop_prod_trans (w : List α) (s : σ) :
    (w.map (trans step)).prod.unop s = w.foldl step s := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, unop_mul, List.foldl_cons, ← ih]; rfl

/-- The map of a concatenation is the composition of the maps. -/
theorem foldl_append_eq_comp (u v : List α) :
    (fun s => (u ++ v).foldl step s) = (fun s => v.foldl step s) ∘ fun s => u.foldl step s := by
  funext s; simp

/-- **States from a scan.**  Applying the scanned maps to the initial state gives the state
before each symbol. -/
theorem getElem_states (w : List α) (s : σ) (i : ℕ)
    (h : i < ((exclScan 1 (w.map (trans step))).map fun f => f.unop s).length) :
    ((exclScan 1 (w.map (trans step))).map fun f => f.unop s)[i] = (w.take i).foldl step s := by
  rw [List.getElem_map, getElem_exclScan, one_mul, ← List.map_take, unop_prod_trans]

/-- **Entry states of chunks.**  Scanning one map per chunk gives the state at which each
chunk starts. -/
theorem getElem_entry (L : List (List α)) (s : σ) (k : ℕ)
    (h : k < (exclScan 1 (L.map fun c : List α => (c.map (trans step)).prod)).length) :
    (exclScan 1 (L.map fun c : List α => (c.map (trans step)).prod))[k].unop s =
      (L.take k).flatten.foldl step s := by
  rw [getElem_exclScan, one_mul, ← unop_prod_trans, List.map_flatten, List.prod_flatten,
    List.map_take, List.map_take, List.map_map]
  rfl

/-- **Skipping repetitions.**  A nonempty run of symbols that all act by the same idempotent
map acts like one of them. -/
theorem foldl_of_idempotent (f : σ → σ) (hf : ∀ s, f (f s) = f s) (w : List α) (hw : w ≠ [])
    (h : ∀ x ∈ w, ∀ s, step s x = f s) (s : σ) : w.foldl step s = f s := by
  induction w generalizing s with
  | nil => exact absurd rfl hw
  | cons x w ih =>
    rw [List.foldl_cons, h x (by simp)]
    by_cases h0 : w = []
    · simp [h0]
    · rw [ih h0 (fun y hy => h y (by simp [hy])), hf]

/-- The same for the automata of Mathlib. -/
theorem dfa_evalFrom (A : DFA α σ) (w : List α) (s : σ) :
    (w.map (trans A.step)).prod.unop s = A.evalFrom s w :=
  unop_prod_trans _ _ _

/-- **Cayley.**  Every monoid consists of maps composed with each other. -/
theorem cayley (M : Type*) [Monoid M] :
    ∃ f : M →* Function.End M, Function.Injective f :=
  ⟨MulAction.toEndHom, fun a b h => by
    have := congrFun h (1 : M)
    change a * 1 = b * 1 at this
    simpa using this⟩

end ParallelAlgorithms
