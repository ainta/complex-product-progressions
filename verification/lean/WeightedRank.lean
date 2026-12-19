/-
Equation (33). Capping a weight at 1/2 costs at most its square
in the comparison with y/(1+y).
-/
import SparseRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Finset Module Submodule
namespace Progression

private theorem cap_weight {x : ℝ} (hx : 0 < x) :
    x - x^2 ≤ min x (1/2) / (1 + min x (1/2)) := by
  rcases le_total x (1/2) with h | h
  · rw [min_eq_left h, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hx.le (sq_nonneg x)]
  · rw [min_eq_right h, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (x-1/2)]

/-- The version of the sparse rank bound for arbitrary positive weights.
All supports are taken from the stated matrix, including any empty rows. -/
theorem weighted_rank_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → J → ℝ) (S : I → Finset J)
    (hs : ∀ i j, j ∈ S i ↔ w i j ≠ 0)
    (x : I → ℝ) (hx : ∀ i, 0 < x i)
    (hc : ∀ j, (∑ i, if j ∈ S i then x i else 0) ≤ 1)
    (hint : ∀ i k, i ≠ k → (S k ∩ S i).card ≤ 1) :
    (∑ i, ((min 5 ((S i).card - 1) : ℕ) : ℝ) * x i) ≤
      (25/12 : ℝ) * finrank ℝ (span ℝ (Set.range w)) + 5 * ∑ i, (x i)^2 := by
  let y (i : I) := min (x i) (1/2)
  have hy (i : I) : 0 < y i := lt_min (hx i) (by norm_num)
  have hu (i : I) : y i ≤ 1/2 := min_le_right _ _
  have hcol (j : J) : (∑ i, if j ∈ S i then y i else 0) ≤ 1 := by
    apply le_trans _ (hc j)
    refine sum_le_sum fun i _ => ?_
    by_cases h : j ∈ S i
    · simp only [if_pos h]
      exact min_le_left _ _
    · simp only [if_neg h, le_refl]
  have hr := sparse_rank_bound w S hs y hy hu hcol hint
  refine le_trans ?_ (add_le_add hr (le_refl (5 * ∑ i, (x i)^2)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let t : ℝ := ((min 5 ((S i).card - 1) : ℕ) : ℝ)
  change t * x i ≤ t * y i / (1 + y i) + 5 * (x i)^2
  have ht : t ≤ 5 := by
    dsimp only [t]
    exact_mod_cast min_le_left 5 ((S i).card - 1)
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hp : x i - (x i)^2 ≤ y i / (1 + y i) := cap_weight (hx i)
  rw [mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_left hp ht0, mul_le_mul_of_nonneg_right ht (sq_nonneg (x i))]

end Progression
