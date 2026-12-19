/-
The nonnegative matrix inequality of Lemma 4.1.
We choose a maximum determinant in coordinates on the column space.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

noncomputable section
open Finset Module Submodule

namespace Progression

private theorem bounded_coordinates {V J : Type} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype J] [Nonempty J] (v : J → V)
    (hs : span ℝ (Set.range v) = ⊤) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V,
      (∀ i, b i ∈ Set.range v) ∧ ∀ i j, |b.repr (v j) i| ≤ 1 := by
  classical
  obtain ⟨u,hu,he,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range v)
  let ι := Fin (finrank ℝ (span ℝ (Set.range v)))
  let e : Basis ι ℝ V := Basis.mk hl ((he.trans hs).ge)
  have ex (i : ι) : ∃ j, v j = e i := by
    rw [show e i = u i from Basis.mk_apply _ _ i]
    exact hu i
  choose j₀ hj₀ using ex
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image (univ : Finset (ι → J))
    (fun f => |e.det (v ∘ f)|) univ_nonempty
  have dpos : 0 < |e.det (v ∘ g)| := by
    have h := hg j₀ (mem_univ _)
    rw [show v ∘ j₀ = ⇑e from funext hj₀, e.det_self, abs_one] at h
    exact lt_of_lt_of_le zero_lt_one h
  obtain ⟨gli,gsp⟩ := e.is_basis_iff_det.mpr (IsUnit.mk0 _ (abs_pos.mp dpos))
  let b : Basis ι ℝ V := Basis.mk gli gsp.ge
  have bdd (i : ι) (j : J) : |b.repr (v j) i| ≤ 1 := by
    have h := hg (Function.update g i j) (mem_univ _)
    rw [Function.comp_update] at h
    have hcr : e.det (v ∘ g) * (b.repr (v j)) i =
        e.det (Function.update (v ∘ g) i (v j)) := by
      have hh := DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update gli gsp.ge i) (v j)
      simp only [LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply,
        MultilinearMap.toLinearMap_apply] at hh
      exact hh
    apply (mul_le_mul_iff_right₀ dpos).mp
    rw [mul_one, ← abs_mul, hcr]
    exact h
  have hdim : finrank ℝ V = finrank ℝ (span ℝ (Set.range v)) := by
    simpa only [ι, Fintype.card_fin] using finrank_eq_card_basis e
  rw [hdim]
  exact ⟨b, fun i => ⟨g i,(Basis.mk_apply gli gsp.ge i).symm⟩, bdd⟩

/-- The sum of the row maxima is bounded by the column rank times H.
Here w j i is the entry of column j in row i. -/
theorem row_max_bound {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (w : J → I → ℝ) (H : ℝ) (hw : ∀ j i, 0 ≤ w j i) (hH : ∀ j, ∑ i, w j i = H) :
    ∑ i, (univ : Finset J).sup' univ_nonempty (fun j => w j i) ≤
      (finrank ℝ (span ℝ (Set.range w)) : ℝ) * H := by
  classical
  let S := span ℝ (Set.range w)
  let v : J → S := fun j => ⟨w j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hs : span ℝ (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    rfl
  obtain ⟨b,hb,hu⟩ := bounded_coordinates v hs
  have bd (i : I) (j : J) : w j i ≤ ∑ k, (b k).val i := by
    have eq : (∑ k, b.repr (v j) k * (b k).val i) = w j i := by
      have h := congrArg S.subtype (b.sum_repr (v j))
      rw [map_sum] at h
      simp_rw [map_smul] at h
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.subtype_apply, v] using
        congrFun h i
    rw [← eq]
    apply Finset.sum_le_sum
    intro k _
    obtain ⟨l,hl⟩ := hb k
    have hn : 0 ≤ (b k).val i := by rw [← hl]; exact hw l i
    exact mul_le_of_le_one_left hn (le_trans (le_abs_self _) (hu k j))
  calc
    _ ≤ ∑ i, ∑ k, (b k).val i := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sup'_le _ _ (fun j _ => bd i j)
    _ = ∑ _k : Fin (finrank ℝ S), H := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨j,hj⟩ := hb k
      rw [← hj]
      exact hH j
    _ = _ := by simp [S]

end Progression
