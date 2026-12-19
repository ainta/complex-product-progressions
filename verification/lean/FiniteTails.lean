/-
The finite row estimate in Section 5.1.
K is the set of retained indices and L consists of the omitted indices.
For a valuation row the spacing hypothesis follows from the ultrametric
inequality. Real entries are allowed, so fractional valuations are covered.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

noncomputable section
namespace Progression
open Finset

private theorem levels {x : ℝ} {D : ℕ} (h : x ≤ D) :
    x ≤ ∑ e ∈ range D, if (e:ℝ) < x then (1:ℝ) else 0 := by
  induction D with
  | zero => simpa using h
  | succ D ih =>
    rw [sum_range_succ]
    by_cases hx : (D:ℝ) < x
    · have hsum : (∑ e ∈ range D, if (e:ℝ) < x then (1:ℝ) else 0) = D := by
        calc
          _ = ∑ _e ∈ range D, (1:ℝ) := by
            apply sum_congr rfl
            intro e he
            have he' : (e:ℝ) < D := by exact_mod_cast mem_range.mp he
            exact if_pos (he'.trans hx)
          _ = _ := by simp
      rw [hsum, if_pos hx]
      simpa using h
    · rw [if_neg hx, add_zero]
      exact ih (le_of_not_gt hx)

private theorem spaced_card {S : Finset ℕ} {N q : ℕ} (hq : 0 < q)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ j ≤ N)
    (hgap : ∀ j ∈ S, ∀ k ∈ S, j < k → j+q ≤ k) :
    S.card ≤ (N-1)/q+1 := by
  let block (j : ℕ) := (j-1)/q
  have order (j : ℕ) (hj : j ∈ S) (k : ℕ) (hk : k ∈ S) (h : j < k) :
      block j < block k := by
    have h' := hgap j hj k hk h
    have hj' := (hS j hj).1
    have hh : (j-1)+q ≤ k-1 := by omega
    have := Nat.div_le_div_right (c:=q) hh
    rw [Nat.add_div_right _ hq] at this
    exact this
  suffices S.card ≤ (range ((N-1)/q+1)).card by simpa
  apply card_le_card_of_injOn block
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right (hS j hj).2 1)))
  · intro j hj k hk heq
    rcases lt_trichotomy j k with h | h | h
    · exact (ne_of_lt (order j hj k hk h) heq).elim
    · exact h
    · exact (ne_of_lt (order k hk j hj h) heq.symm).elim

/-- For a row above p, the total left after h largest entries are
removed is at most the sum of the residue-class counts with h removed.
The bound needs only the spacing of entries above each integer level.
The case with fewer than h columns has no omitted entries. -/
theorem finite_row_tail (N p h : ℕ) (hp : 2 ≤ p) (hh : 1 ≤ h)
    (K L : Finset ℕ) (t : ℕ → ℝ)
    (hidx : ∀ j ∈ K ∪ L, 1 ≤ j ∧ j ≤ N) (hdis : Disjoint K L)
    (hsize : L.Nonempty → h ≤ K.card)
    (htop : ∀ j ∈ L, ∀ k ∈ K, t j ≤ t k)
    (hgap : ∀ j ∈ K ∪ L, ∀ k ∈ K ∪ L, j < k → ∀ e : ℕ,
      (e:ℝ) < t j → (e:ℝ) < t k → j + p^(e+1) ≤ k) :
    (∑ j ∈ L, t j) ≤
      ∑ e ∈ range N, (((N-1) / p^(e+1) + 1 - h : ℕ) : ℝ) := by
  let above (e : ℕ) := L.filter fun j => (e:ℝ) < t j
  have count (e : ℕ) : (above e).card ≤ (N-1) / p^(e+1) + 1 - h := by
    by_cases he : (above e).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
      exact Nat.zero_le _
    obtain ⟨i, hi⟩ := he
    obtain ⟨hiL,hit⟩ := mem_filter.mp hi
    have hsub : above e ⊆ L := filter_subset _ _
    have keep := hsize ⟨i,hiL⟩
    have hi' (j : ℕ) (hj : j ∈ K ∪ above e) : j ∈ K ∪ L ∧ (e:ℝ) < t j := by
      rcases mem_union.mp hj with h | h
      · exact ⟨mem_union_left _ h, hit.trans_le (htop i hiL j h)⟩
      · exact ⟨mem_union_right _ (hsub h), (mem_filter.mp h).2⟩
    have hcard : (K ∪ above e).card ≤ (N-1) / p^(e+1) + 1 := by
      refine spaced_card (pow_pos (by omega : 0 < p) _) (fun j hj => hidx j (hi' j hj).1) ?_
      intro j hj k hk hjk
      exact hgap j (hi' j hj).1 k (hi' k hk).1 hjk e (hi' j hj).2 (hi' k hk).2
    rw [card_union_of_disjoint (Disjoint.mono_right hsub hdis)] at hcard
    omega
  have bound (j : ℕ) (hj : j ∈ L) : t j ≤ N := by
    by_contra! he
    have hpow : N+1 < p^(N+1) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp (N+1))
    have hcount := count N
    rw [Nat.div_eq_of_lt (show N-1 < p^(N+1) by omega)] at hcount
    have hpos : 0 < (above N).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩⟩
    omega
  calc
    _ ≤ ∑ j ∈ L, ∑ e ∈ range N, if (e:ℝ) < t j then (1:ℝ) else 0 :=
      sum_le_sum fun j hj => levels (bound j hj)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun e _ => ?_
      rw [sum_boole]
      exact Nat.cast_le.mpr (count e)

end Progression
