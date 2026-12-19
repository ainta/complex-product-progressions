/-
Prime coordinates on complex factors.
For each prime, first take its valuation on rational units, with values in ℚ.
Divisibility of the additive group ℚ extends the map to all complex units.
Only the homomorphism law and the values on positive primes will be used.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Progression

private def rationalUnits : Additive ℚˣ →+ Additive ℂˣ :=
  MonoidHom.toAdditive (Units.map (Rat.castHom ℂ).toMonoidHom)

private theorem rationalUnits_injective : Function.Injective rationalUnits := by
  intro x y h
  apply (Additive.toMul : Additive ℚˣ ≃ ℚˣ).injective
  exact (Units.map_injective (f := (Rat.castHom ℂ).toMonoidHom)
    (Rat.cast_injective (α := ℂ))) (congrArg Additive.toMul h)

private def valuation (p : ℕ) (hp : p.Prime) : Additive ℚˣ →+ ℚ := by
  have : Fact p.Prime := ⟨hp⟩
  refine AddMonoidHom.mk' (fun z => (padicValRat p (z.toMul : ℚ) : ℚ)) ?_
  intro x y
  change (padicValRat p ((x.toMul : ℚ) * (y.toMul : ℚ)) : ℚ) = _
  rw [padicValRat.mul x.toMul.ne_zero y.toMul.ne_zero, Int.cast_add]

private theorem exists_extension (p : ℕ) (hp : p.Prime) :
    ∃ h : Additive ℂˣ →+ ℚ, h.comp rationalUnits = valuation p hp :=
  (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    rationalUnits rationalUnits_injective (valuation p hp)

def primeCoordinate (p : ℕ) (hp : p.Prime) (z : ℂ) : ℚ :=
  if hz : z ≠ 0 then
    (exists_extension p hp).choose (Additive.ofMul (Units.mk0 z hz))
  else 0

theorem primeCoordinate_mul (p : ℕ) (hp : p.Prime) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    primeCoordinate p hp (z * w) = primeCoordinate p hp z + primeCoordinate p hp w := by
  simp only [primeCoordinate, dif_pos (mul_ne_zero hz hw), dif_pos hz, dif_pos hw]
  rw [← map_add]
  congr 1
  apply (Additive.toMul : Additive ℂˣ ≃ ℂˣ).injective
  apply Units.ext
  rfl

theorem primeCoordinate_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    primeCoordinate p hp q = if p = q then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hqR : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hh := DFunLike.congr_fun (exists_extension p hp).choose_spec
    (Additive.ofMul (Units.mk0 (q : ℚ) hqR))
  rw [AddMonoidHom.comp_apply] at hh
  have e : rationalUnits (Additive.ofMul (Units.mk0 (q : ℚ) hqR)) =
      Additive.ofMul (Units.mk0 (q : ℂ) hqC) := by
    apply (Additive.toMul : Additive ℂˣ ≃ ℂˣ).injective
    apply Units.ext
    change ((q : ℚ) : ℂ) = (q : ℂ)
    simp
  rw [e] at hh
  rw [primeCoordinate, dif_pos hqC, hh]
  change (padicValRat p (q : ℚ) : ℚ) = _
  by_cases h : p = q
  · subst q
    rw [padicValRat.self hp.one_lt]
    simp
  · have hnd : ¬p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
    simp [h]

end Progression
