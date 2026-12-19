/-
Weighted selection argument in Lemma 6.1.
R is the set of currently uncovered columns in a fixed row.
-/
import RowScore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
namespace Progression.Rows

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

/-- Other rows meeting the uncovered columns have limited total weight,
counting each row once for each intersection. -/
private theorem overlap_budget (S : I → Finset J) (y : I → ℝ)
    (hc : ∀ j, (∑ i, if j ∈ S i then y i else 0) ≤ 1)
    (k : I) (R : Finset J) (hR : R ⊆ S k) :
    (∑ i ∈ univ.erase k, y i * ((R ∩ S i).card : ℝ)) ≤ R.card * (1-y k) := by
  have expand (i : I) : y i * ((R ∩ S i).card : ℝ) =
      ∑ j ∈ R, if j ∈ S i then y i else 0 := by
    rw [← sum_filter]
    have eq : R.filter (fun j => j ∈ S i) = R ∩ S i := by ext; simp
    rw [eq, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ R, (1-y k) := by
      apply sum_le_sum
      intro j hj
      have h := hc j
      rw [← sum_erase_add _ _ (mem_univ k), if_pos (hR hj)] at h
      exact le_sub_iff_add_le.mpr h
    _ = _ := by simp [mul_sub]

/-- Deleting a different row can remove at most one of the columns in R. -/
private theorem other_loss {R V : Finset J} (h : (R ∩ V).card ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) :
    score b R.card - score b (R \ V).card =
      ((R ∩ V).card : ℝ) * drop b R.card := by
  have ha := Finset.card_sdiff_add_card_inter R V
  rcases (show (R ∩ V).card = 0 ∨ (R ∩ V).card = 1 by omega) with h0|h1
  · rw [show (R \ V).card = R.card by omega, h0]
    simp
  · rw [show R.card = (R \ V).card + 1 by omega, h1, loss_one hb]
    simp

private theorem row_budget (S : I → Finset J) (y : I → ℝ)
    (hy : ∀ i, 0 < y i) (hu : ∀ i, y i ≤ 1/2)
    (hc : ∀ j, (∑ i, if j ∈ S i then y i else 0) ≤ 1)
    (hint : ∀ i k, i ≠ k → ((S k) ∩ (S i)).card ≤ 1)
    (k : I) (R : Finset J) (hR : R ⊆ S k) :
    (∑ i, y i * (score (param (y k)) R.card -
      score (param (y k)) (R \ S i).card)) ≤
      if R.Nonempty then y k else 0 := by
  by_cases hn : R.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  rw [if_pos hn]
  let b := param (y k)
  have hb : 0 ≤ b := param_nonneg (hy k) (hu k)
  have diag : R \ S k = ∅ := sdiff_eq_empty_iff_subset.mpr hR
  rw [← sum_erase_add _ _ (mem_univ k), diag, card_empty, score_zero, sub_zero]
  have loss : (∑ i ∈ univ.erase k,
        y i * (score b R.card - score b (R \ S i).card)) =
      (∑ i ∈ univ.erase k, y i * ((R ∩ S i).card : ℝ)) * drop b R.card := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := (mem_erase.mp hi).1
    have hcard : (R ∩ S i).card ≤ 1 := by
      apply le_trans _ (hint i k hi')
      exact card_le_card (inter_subset_inter hR (Subset.refl _))
    rw [other_loss hcard hb, mul_assoc]
  rw [loss]
  have heq := balance (hy k) (hu k) (Nat.ne_of_gt (card_pos.mpr hn))
  have hle := mul_le_mul_of_nonneg_right (overlap_budget S y hc k R hR)
    (drop_nonneg hb R.card)
  dsimp only [b] at *
  linarith

def potential (S : I → Finset J) (y : I → ℝ) (U : Finset J) : ℝ :=
  ∑ k, score (param (y k)) (U ∩ S k).card

/-- When some row still sees an uncovered column, one such row decreases
the potential by at most one. -/
theorem pick_row (S : I → Finset J) (y : I → ℝ)
    (hy : ∀ i, 0 < y i) (hu : ∀ i, y i ≤ 1/2)
    (hc : ∀ j, (∑ i, if j ∈ S i then y i else 0) ≤ 1)
    (hint : ∀ i k, i ≠ k → (S k ∩ S i).card ≤ 1)
    (U : Finset J) (hne : ∃ i, (U ∩ S i).Nonempty) :
    ∃ i, (U ∩ S i).Nonempty ∧ potential S y U - potential S y (U \ S i) ≤ 1 := by
  let loss (i : I) := potential S y U - potential S y (U \ S i)
  have bound : ∑ i, y i * loss i ≤
      ∑ k, if (U ∩ S k).Nonempty then y k else 0 := by
    have eq (i k : I) : (U \ S i) ∩ S k = (U ∩ S k) \ S i := by
      ext j
      simp only [mem_inter, mem_sdiff]
      tauto
    simp only [loss, potential, ← Finset.sum_sub_distrib, eq, Finset.mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    exact row_budget S y hy hu hc hint k (U ∩ S k) inter_subset_right
  by_contra! hf
  have strict (i : I) (hi : (U ∩ S i).Nonempty) : y i < y i * loss i := by
    exact lt_mul_of_one_lt_right (hy i) (hf i hi)
  apply not_lt_of_ge bound
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : (U ∩ S i).Nonempty
    · rw [if_pos hi]
      exact (strict i hi).le
    · have heq : U \ S i = U := by
        ext j
        simp only [mem_sdiff]
        exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hi ⟨j, mem_inter.mpr ⟨h,h'⟩⟩⟩⟩
      simp only [if_neg hi, loss, heq, sub_self, mul_zero, le_refl]
  · obtain ⟨i,hi⟩ := hne
    exact ⟨i, mem_univ i, by rw [if_pos hi]; exact strict i hi⟩

end Progression.Rows
