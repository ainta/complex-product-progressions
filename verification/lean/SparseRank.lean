/-
Lemma 6.1. The active-row selection rule yields a rank lower bound.
The subspace L records rows already chosen. Every element of L is
zero at every column in the remaining set U.
-/
import RowSelection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

noncomputable section
open Finset Module Submodule
namespace Progression
open Rows

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

private theorem potential_le_rank (w : I → J → ℝ) (S : I → Finset J)
    (hs : ∀ i j, j ∈ S i ↔ w i j ≠ 0)
    (y : I → ℝ) (hy : ∀ i, 0 < y i) (hu : ∀ i, y i ≤ 1/2)
    (hc : ∀ j, (∑ i, if j ∈ S i then y i else 0) ≤ 1)
    (hint : ∀ i k, i ≠ k → (S k ∩ S i).card ≤ 1)
    (U : Finset J) (L : Submodule ℝ (J → ℝ))
    (hL : L ≤ span ℝ (Set.range w))
    (hz : ∀ f ∈ L, ∀ j ∈ U, f j = 0) :
    potential S y U + (finrank ℝ L : ℝ) ≤ (finrank ℝ (span ℝ (Set.range w)) : ℝ) := by
  classical
  induction U using Finset.strongInductionOn generalizing L with
  | _ U ih =>
    by_cases hne : ∃ i, (U ∩ S i).Nonempty
    · obtain ⟨i,⟨j,hj⟩,hdrop⟩ := pick_row S y hy hu hc hint U hne
      obtain ⟨hjU,hji⟩ := Finset.mem_inter.mp hj
      have sub : U \ S i ⊂ U := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        exact (mem_sdiff.mp (h hjU)).2 hji
      let L' := L ⊔ span ℝ ({w i} : Set (J → ℝ))
      have hlt : L < L' := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro he
        have hw : w i ∈ L' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        rw [← he] at hw
        exact (hs i j).mp hji (hz _ hw j hjU)
      have hL' : L' ≤ span ℝ (Set.range w) :=
        sup_le hL ((span_singleton_le_iff_mem _ _).mpr
          (Submodule.subset_span (Set.mem_range_self i)))
      have hz' : ∀ f ∈ L', ∀ k ∈ U \ S i, f k = 0 := by
        intro f hf k hk
        obtain ⟨hkU,hki⟩ := mem_sdiff.mp hk
        obtain ⟨g,hg,l,hl,rfl⟩ := Submodule.mem_sup.mp hf
        obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hl
        have hw : w i k = 0 := by_contra fun h => hki ((hs i k).mpr h)
        simp [hz g hg k hkU, hw]
      have hrec := ih (U \ S i) sub L' hL' hz'
      have hd : (finrank ℝ L : ℝ) + 1 ≤ (finrank ℝ L' : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt))
      linarith
    · have hzero : potential S y U = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [not_nonempty_iff_eq_empty.mp (show ¬(U ∩ S i).Nonempty from
          fun h => hne ⟨i,h⟩), card_empty, score_zero]
      rw [hzero, zero_add]
      exact_mod_cast (Submodule.finrank_mono hL)

/-- For rows whose supports meet pairwise in at most one column, truncated
weighted support counts are bounded by 25/12 times the row rank. -/
theorem sparse_rank_bound (w : I → J → ℝ) (S : I → Finset J)
    (hs : ∀ i j, j ∈ S i ↔ w i j ≠ 0)
    (y : I → ℝ) (hy : ∀ i, 0 < y i) (hu : ∀ i, y i ≤ 1/2)
    (hc : ∀ j, (∑ i, if j ∈ S i then y i else 0) ≤ 1)
    (hint : ∀ i k, i ≠ k → (S k ∩ S i).card ≤ 1) :
    (∑ i, ((min 5 ((S i).card - 1) : ℕ) : ℝ) * y i / (1+y i)) ≤
      (25/12 : ℝ) * finrank ℝ (span ℝ (Set.range w)) := by
  have h := potential_le_rank w S hs y hy hu hc hint univ ⊥ bot_le
    (by
      intro f hf j _
      have he : f = 0 := by simpa using hf
      rw [he]
      rfl)
  have h' : (∑ i, score (param (y i)) (S i).card) ≤
      (finrank ℝ (span ℝ (Set.range w)) : ℝ) := by
    simpa [potential] using h
  calc
    _ ≤ ∑ i, (25/12 : ℝ) * score (param (y i)) (S i).card :=
      Finset.sum_le_sum (fun i _ => cutoff_le_score (hy i) (hu i) _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h' (by norm_num)

end Progression
