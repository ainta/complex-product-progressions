/-
Finite recurrence for the overlapping-support inequality.
The variable b is 1/y - 2. For 0 < y ≤ 1/2, it is nonnegative.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Progression
namespace Rows

def remaining (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => remaining b n * (((n:ℝ)+1)*(b+1)) / (((n:ℝ)+1)*(b+1)+1)

def score (b : ℝ) (n : ℕ) := 1 - remaining b n

def param (y : ℝ) := 1 / y - 2

def drop (b : ℝ) (n : ℕ) := remaining b n / ((n:ℝ)*(b+1))

@[simp] theorem score_zero (b : ℝ) : score b 0 = 0 := by simp [score, remaining]

theorem param_nonneg {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2) : 0 ≤ param y := by
  unfold param
  rw [sub_nonneg, le_div_iff₀ hy]
  linarith

private theorem rem_pos {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 < remaining b n := by
  induction n with
  | zero => simp [remaining]
  | succ n h => rw [remaining]; positivity

theorem drop_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ drop b n := by
  unfold drop
  have h := rem_pos hb n
  positivity

theorem loss_one {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    score b (n+1) - score b n = drop b (n+1) := by
  simp only [score, drop, remaining, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem score_mono {b : ℝ} (hb : 0 ≤ b) : Monotone (score b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [← sub_nonneg, loss_one hb]
  exact drop_nonneg hb _

theorem balance {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2) {n : ℕ} (hn : n ≠ 0) :
    y * score (param y) n + ((n:ℝ) * (1-y)) * drop (param y) n = y := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp : 0 < param y + 1 := by have := param_nonneg hy hy'; positivity
  have h : 1-y = y * (param y + 1) := by unfold param; field_simp; ring
  unfold score drop
  rw [h]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem score_six {b : ℝ} (hb : 0 ≤ b) :
    (12/5) / (b+3) ≤ score b 6 := by
  simp only [score, remaining, Nat.cast_ofNat, Nat.cast_zero]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

private theorem score_four {b : ℝ} (hb : 0 ≤ b) :
    2 / (b+3) ≤ score b 4 := by
  simp only [score, remaining, Nat.cast_ofNat, Nat.cast_zero]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

private theorem score_one {b : ℝ} (hb : 0 ≤ b) :
    1 / (b+3) ≤ score b 1 := by
  simp only [score, remaining, Nat.cast_zero]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem cutoff_le_score {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2) (n : ℕ) :
    (min 5 (n-1) : ℕ) * y / (1+y) ≤ (25/12 : ℝ) * score (param y) n := by
  have hb := param_nonneg hy hy'
  have eq : y / (1+y) = 1 / (param y + 3) := by
    have hd : 0 < param y + 3 := by positivity
    rw [div_eq_div_iff (by positivity : 1 + y ≠ 0) hd.ne']
    unfold param
    field_simp
    ring
  rw [mul_div_assoc, eq]
  have hnn : (0 : ℝ) ≤ 1 / (param y + 3) := by positivity
  by_cases h6 : 6 ≤ n
  · have h := le_trans (score_six hb) (score_mono hb h6)
    rw [show min 5 (n-1) = 5 by omega]
    push_cast
    rw [show (12/5 : ℝ)/(param y+3) = 12/5 * (1/(param y+3)) by ring] at h
    linarith
  by_cases h4 : 4 ≤ n
  · have h := le_trans (score_four hb) (score_mono hb h4)
    rw [show (2:ℝ)/(param y+3) = 2 * (1/(param y+3)) by ring] at h
    have hle : ((min 5 (n-1) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show min 5 (n-1) ≤ 4 by omega)
    apply le_trans (mul_le_mul_of_nonneg_right hle hnn)
    linarith
  by_cases h1 : 1 ≤ n
  · have h := le_trans (score_one hb) (score_mono hb h1)
    have hle : ((min 5 (n-1) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show min 5 (n-1) ≤ 2 by omega)
    apply le_trans (mul_le_mul_of_nonneg_right hle hnn)
    linarith
  · rw [show n = 0 by omega]
    simp

end Rows
end Progression
