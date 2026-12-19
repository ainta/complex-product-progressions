/-
The linear algebra step of Proposition 3.1.
A column is indexed by a factor and a small prime. Our map has one row
for each large-prime/small-prime pair, and one row for each triple.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset Module
open scoped Classical

namespace Progression

variable {I J B T : Type}

/-- Use a nonzero coordinate chosen from the support. The same coordinate
is chosen for opposite vectors, so this scalar is odd. -/
private def atChoice (s : Set I) (v : I → ℚ) : ℚ :=
  if hv : s.Nonempty then v hv.choose else 0

private def pivot (v : I → ℚ) : ℚ := atChoice (Function.support v) v

private theorem pivot_ne {v : I → ℚ} (h : v ≠ 0) : pivot v ≠ 0 := by
  have hv : (Function.support v).Nonempty := by
    by_contra he
    apply h
    funext i
    by_contra hi
    exact he ⟨i, hi⟩
  rw [pivot, atChoice, dif_pos hv]
  exact hv.choose_spec

private theorem pivot_neg (v : I → ℚ) : pivot (-v) = -pivot v := by
  rw [pivot, pivot, Function.support_neg]
  unfold atChoice
  split <;> simp

/-- A square times a linear form, evaluated at three specified coordinates. -/
private def polar (v x : I → ℚ) (a b c : I) : ℚ :=
  v a * v b * x c + v a * v c * x b + v b * v c * x a

private theorem polar_pair (u v : I → ℚ) (a b c : I) :
    polar u (fun i => u i / 3 + v i) a b c +
    polar v (fun i => v i / 3 + u i) a b c =
    (u a + v a) * (u b + v b) * (u c + v c) := by
  unfold polar
  ring

/-- The first component represents the large primes. The second records
squarefree cubic coefficients for the specified triples. -/
private def block (a b c : T → I) (v : I → ℚ) (w : J → ℚ) (x : I → ℚ) :
    (J → I → ℚ) × (T → ℚ) :=
  (fun j i => w j * x i, fun t => pivot v * polar v x (a t) (b t) (c t))

private theorem block_zero (a b c : T → I) (v : I → ℚ) (w : J → ℚ) :
    block a b c v w 0 = 0 := by
  ext <;> simp [block, polar]

private def coefficientMap [Fintype B] (a b c : T → I)
    (v : B → I → ℚ) (w : B → J → ℚ) :
    (B → I → ℚ) →ₗ[ℚ] (J → I → ℚ) × (T → ℚ) where
  toFun f := ∑ u, block a b c (v u) (w u) (f u)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ext <;> simp [block, polar] <;> ring
  map_smul' r f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ext <;> simp [block, polar] <;> ring

private theorem block_mem [Fintype B] (a b c : T → I)
    (v : B → I → ℚ) (w : B → J → ℚ) (u : B) (x : I → ℚ) :
    block a b c (v u) (w u) x ∈ LinearMap.range (coefficientMap a b c v w) := by
  classical
  refine ⟨Pi.single u x, ?_⟩
  change ∑ y, block a b c (v y) (w y) ((Pi.single u x : B → I → ℚ) y) = _
  rw [Finset.sum_eq_single u]
  · rw [Pi.single_eq_same]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, block_zero]
  · simp

private theorem large_mem [Fintype B] [Fintype J] [DecidableEq J]
    (a b c : T → I) (v : B → I → ℚ) (w : B → J → ℚ)
    (hl : ∀ j, ∃ u z, v z = -v u ∧ w u + w z = Pi.single j 1)
    (y : J → I → ℚ) :
    (y, 0) ∈ LinearMap.range (coefficientMap a b c v w) := by
  let S := LinearMap.range (coefficientMap a b c v w)
  have step (j : J) : (Pi.single j (y j), (0 : T → ℚ)) ∈ S := by
    obtain ⟨u,z,hv,hw⟩ := hl j
    have h := S.add_mem (block_mem a b c v w u (y j)) (block_mem a b c v w z (y j))
    convert h using 1
    apply Prod.ext
    · funext k i
      change (Pi.single j (y j) : J → I → ℚ) k i = w u k * y j i + w z k * y j i
      rw [← add_mul, ← Pi.add_apply, hw]
      by_cases hkj : k = j <;> simp [hkj]
    · funext t
      simp [block, hv, pivot_neg, polar]
  have h := S.sum_mem (t := univ)
    (f := fun j => (Pi.single j (y j), (0 : T → ℚ))) (fun j _ => step j)
  convert h using 1
  apply Prod.ext
  · simp [Prod.fst_sum, Finset.univ_sum_single]
  · simp [Prod.snd_sum]

private theorem small_mem [Fintype B] [Fintype J] [DecidableEq J]
    (a b c : T → I) (v : B → I → ℚ) (w : B → J → ℚ)
    (hl : ∀ j, ∃ u z, v z = -v u ∧ w u + w z = Pi.single j 1)
    (u : B) (x : I → ℚ) :
    (0, fun t => polar (v u) x (a t) (b t) (c t)) ∈
      LinearMap.range (coefficientMap a b c v w) := by
  let S := LinearMap.range (coefficientMap a b c v w)
  by_cases hu : v u = 0
  · have hz : (fun t => polar (v u) x (a t) (b t) (c t)) = 0 := by
      funext t
      simp [hu, polar]
    rw [hz]
    exact S.zero_mem
  have h₁ := block_mem a b c v w u x
  have h₂ := large_mem a b c v w hl (fun j i => w u j * x i)
  have h := S.smul_mem (pivot (v u))⁻¹ (S.sub_mem h₁ h₂)
  convert h using 1
  have hn := pivot_ne hu
  apply Prod.ext
  · funext j i
    simp [block]
  · funext t
    simp [block, hn]

/-- Count independent large-prime coordinates and distinguished triples.
The hypothesis on triples asks that the given pair sum has product one
on the selected three coordinates and zero on every other triple. -/
theorem cube_bound [Fintype B] [Fintype J] [Fintype I] [Fintype T]
    [DecidableEq J] [DecidableEq T]
    (a b c : T → I) (v : B → I → ℚ) (w : B → J → ℚ)
    (hl : ∀ j, ∃ u z, v z = -v u ∧ w u + w z = Pi.single j 1)
    (ht : ∀ t : T, ∃ u z, ∀ d : T,
      (v u (a d) + v z (a d)) * (v u (b d) + v z (b d)) *
      (v u (c d) + v z (c d)) = if d = t then 1 else 0) :
    Fintype.card J * Fintype.card I + Fintype.card T ≤
      Fintype.card B * Fintype.card I := by
  let S := LinearMap.range (coefficientMap a b c v w)
  have step (t : T) : ((0 : J → I → ℚ), Pi.single t (1 : ℚ)) ∈ S := by
    obtain ⟨u,z,h⟩ := ht t
    have hu := small_mem a b c v w hl u (fun i => v u i / 3 + v z i)
    have hz := small_mem a b c v w hl z (fun i => v z i / 3 + v u i)
    have hadd := S.add_mem hu hz
    convert hadd using 1
    apply Prod.ext
    · simp
    · funext d
      change (Pi.single t (1 : ℚ) : T → ℚ) d =
        polar (v u) (fun i => v u i / 3 + v z i) (a d) (b d) (c d) +
        polar (v z) (fun i => v z i / 3 + v u i) (a d) (b d) (c d)
      rw [Pi.single_apply, polar_pair, h]
  have right (y : T → ℚ) : ((0 : J → I → ℚ), y) ∈ S := by
    have h := S.sum_mem (t := univ)
      (f := fun t => y t • ((0 : J → I → ℚ), Pi.single t (1 : ℚ)))
      (fun t _ => S.smul_mem (y t) (step t))
    convert h using 1
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext d
      simp [Prod.snd_sum, sum_apply, Pi.single_apply]
  have surj : Function.Surjective (coefficientMap a b c v w) := by
    rintro ⟨x,y⟩
    have h := S.add_mem (large_mem a b c v w hl x) (right y)
    rw [Prod.mk_add_mk, add_zero, zero_add] at h
    exact h
  have h := LinearMap.finrank_le_finrank_of_surjective surj
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi,
    Module.finrank_pi, Module.finrank_pi_fintype, Module.finrank_pi] at h
  simpa using h

end Progression
