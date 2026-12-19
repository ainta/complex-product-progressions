/-
Finite algebra in the discriminant estimate (39).
The inputs are the negative parts of the root valuations, the leading
coefficient valuation, the valuations of differences, and the clipped
weights. The proof takes the ultrametric inequalities and the primitive
content identity as hypotheses. The polynomial facts are proved on paper.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace Progression
open Finset

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

omit [DecidableEq I] in
private theorem expand_by_groups (g : I → G) (a : I → ℝ) :
    (∑ z, (∑ i, if g i = z then a i else 0)^2) =
      ∑ i, ∑ k, if g i = g k then a i * a k else 0 := by
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ _)]
  by_cases he : g i = g k
  · simp [he, mul_comm]
  · simp [he]

private theorem correction (v : I → I → ℝ) (eta : I → ℝ) (u : ℝ)
    (hcontent : u = -∑ i, eta i) :
    (∑ i, ∑ k ∈ univ.erase i, (v i k - eta i - eta k)) =
      2 * ((Fintype.card I : ℝ) - 1) * u + ∑ i, ∑ k ∈ univ.erase i, v i k := by
  have erased (i : I) (f : I → ℝ) :
      (∑ k ∈ univ.erase i, f k) = (∑ k, f k) - f i :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
  simp only [erased, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hcontent]
  ring

/-- Group weights obey (39) with the ordered-pair formula for the
discriminant on the right. Put a = 0 on roots omitted from the groups. -/
theorem local_discriminant_bound (g : I → G) (a eta : I → ℝ)
    (u : ℝ) (v : I → I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1)
    (he : ∀ i, eta i ≤ 0) (hcontent : u = -∑ i, eta i)
    (hall : ∀ i k, i ≠ k → min (eta i) (eta k) ≤ v i k)
    (hnear : ∀ i k, i ≠ k → g i = g k → 0 < a i → 0 < a k →
      min (a i) (a k) ≤ v i k) :
    (∑ z, (∑ i, if g i = z then a i else 0)^2) ≤
      (Fintype.card I : ℝ) +
       (2 * ((Fintype.card I : ℝ) - 1) * u + ∑ i, ∑ k ∈ univ.erase i, v i k) := by
  rw [expand_by_groups, ← correction v eta u hcontent]
  have card : (Fintype.card I : ℝ) = ∑ _i : I, (1 : ℝ) := by simp
  rw [card, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ i), if_pos rfl, add_comm]
  refine add_le_add (by nlinarith [ha i, hu i]) (sum_le_sum ?_)
  intro k hk
  have hne := Ne.symm (mem_erase.mp hk).1
  have hb : 0 ≤ v i k - eta i - eta k := by
    have h' : eta i + eta k ≤ min (eta i) (eta k) :=
      le_min (by linarith [he k]) (by linarith [he i])
    linarith [h'.trans (hall i k hne)]
  split
  next h =>
    rcases (ha i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]; exact hb
    rcases (ha k).eq_or_lt with hk' | hk'
    · rw [← hk', mul_zero]; exact hb
    have hmul : a i * a k ≤ min (a i) (a k) := by
      refine le_min ?_ ?_
      · nlinarith [hu k]
      · nlinarith [hu i]
    linarith [hmul.trans (hnear i k hne h hi hk'), he i, he k]
  next => exact hb

end Progression
