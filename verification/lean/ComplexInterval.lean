/-
The finite inequality of Proposition 3.1 for arbitrary complex factors.
We count triples as three-element sets and allow any subset P of the primes ≤ M.
Taking P to consist of the first m primes gives the stated inequality.
-/
import PrimeCoordinates
import CubeDimension
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

noncomputable section
open Finset

namespace Progression

/-- The unordered triples in P whose product is at most M. -/
def legalTriples (M : ℕ) (P : Finset ℕ) : Finset (Finset ℕ) :=
  (P.powersetCard 3).filter (fun s => (∏ p ∈ s, p) ≤ M)

/-- Each positive integer up to M is a pairwise product from C.
The two elements are allowed to coincide. -/
def Covers (C : Finset ℂ) (M : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ M → ∃ u z : ↥C, (u.val * z.val : ℂ) = ↑k

private theorem triple_info {M : ℕ} {P : Finset ℕ} (t : ↥(legalTriples M P)) :
    t.val ⊆ P ∧ t.val.card = 3 ∧ (∏ p ∈ t.val, p) ≤ M := by
  obtain ⟨ht,hle⟩ := mem_filter.mp t.property
  exact ⟨(mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2,hle⟩

private theorem pick_triple {M : ℕ} {P : Finset ℕ} (t : ↥(legalTriples M P)) :
    ∃ a b c : ↥P, a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val ∧
      t.val = {a.val, b.val, c.val} := by
  obtain ⟨hsub, hcard, _⟩ := triple_info t
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp hcard
  rw [hs] at hsub
  exact ⟨⟨a,hsub (by simp)⟩,⟨b,hsub (by simp)⟩,⟨c,hsub (by simp)⟩,hab,hac,hbc,hs⟩

private theorem repr_coordinate {C : Finset ℂ} {u z : ↥C} {k : ℕ} (hk : 0 < k)
    (he : u.val * z.val = (k : ℂ)) (p : ℕ) (hp : p.Prime) :
    primeCoordinate p hp u.val + primeCoordinate p hp z.val =
      primeCoordinate p hp (k : ℂ) := by
  have h : u.val * z.val ≠ 0 := he ▸ Nat.cast_ne_zero.mpr hk.ne'
  have h' := mul_ne_zero_iff.mp h
  rw [← primeCoordinate_mul p hp h'.1 h'.2, he]

private theorem triple_value {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (p : ℕ) (hp : p.Prime) :
    primeCoordinate p hp ((↑(a*b*c) : ℂ)) =
      if p ∈ ({a,b,c} : Finset ℕ) then 1 else 0 := by
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne_zero
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne_zero
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne_zero
  rw [Nat.cast_mul, Nat.cast_mul, primeCoordinate_mul _ _ (mul_ne_zero ha' hb') hc',
      primeCoordinate_mul _ _ ha' hb', primeCoordinate_prime _ _ hp ha,
      primeCoordinate_prime _ _ hp hb, primeCoordinate_prime _ _ hp hc]
  by_cases hpa : p = a
  · subst p
    simp [hab, hac]
  by_cases hpb : p = b
  · subst p
    simp [hpa,hbc]
  by_cases hpc : p = c
  · subst p
    simp [hpa,hpb]
  · simp [hpa,hpb,hpc]

private theorem distinguish {M : ℕ} {P : Finset ℕ}
    (t d : ↥(legalTriples M P)) (a b c : ℕ) (hd : d.val = {a,b,c}) :
    ((if a ∈ t.val then 1 else 0 : ℚ) * (if b ∈ t.val then 1 else 0) *
      (if c ∈ t.val then 1 else 0)) = if d = t then 1 else 0 := by
  by_cases e : d = t
  · subst t
    simp [hd]
  rw [if_neg e]
  by_cases ha : a ∈ t.val
  · by_cases hb : b ∈ t.val
    · by_cases hc : c ∈ t.val
      · exfalso
        apply e
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le
        · rw [hd]
          intro p hp
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with h | h | h
          · exact h.symm ▸ ha
          · exact h.symm ▸ hb
          · exact h.symm ▸ hc
        · rw [(triple_info t).2.1, (triple_info d).2.1]
      · simp [hc]
    · simp [hb]
  · simp [ha]

/-- Every finite complex factor set C covering [1,M], for any chosen set P
of primes up to M, satisfies |C|m ≥ (π(M)-m)m + T, where m = |P|. -/
theorem complex_interval_bound (C : Finset ℂ) (M : ℕ) (P : Finset ℕ)
    (hC : Covers C M) (hP : P ⊆ Nat.primesLE M) :
    (Nat.primeCounting M - P.card) * P.card + (legalTriples M P).card ≤
      C.card * P.card := by
  let L := Nat.primesLE M \ P
  let T := legalTriples M P
  have primeP (i : ↥P) := Nat.prime_of_mem_primesLE (hP i.property)
  have primeL (j : ↥L) := Nat.prime_of_mem_primesLE (mem_sdiff.mp j.property).1
  let v : ↥C → ↥P → ℚ := fun u i => primeCoordinate i.val (primeP i) u.val
  let w : ↥C → ↥L → ℚ := fun u j => primeCoordinate j.val (primeL j) u.val
  have hl : ∀ j : ↥L, ∃ u z, v z = -v u ∧ w u + w z = Pi.single j 1 := by
    intro j
    obtain ⟨hj, hjP⟩ := mem_sdiff.mp j.property
    obtain ⟨u,z,he⟩ := hC j.val (primeL j).pos (Nat.le_of_mem_primesLE hj)
    refine ⟨u,z,?_,?_⟩
    · funext i
      have hne : i.val ≠ j.val := fun h => hjP (h ▸ i.property)
      have hh : v u i + v z i = 0 := by
        dsimp only [v]
        rw [repr_coordinate (primeL j).pos he, primeCoordinate_prime _ _ _ (primeL j), if_neg hne]
      change v z i = -(v u i)
      linarith
    · funext k
      simp only [Pi.add_apply, w, repr_coordinate (primeL j).pos he,
        primeCoordinate_prime _ _ _ (primeL j), Pi.single_apply, Subtype.val_inj]
  choose a b c hf using (fun t : ↥T => pick_triple (M := M) (P := P) t)
  have ht : ∀ t : ↥T, ∃ u z, ∀ d : ↥T,
      (v u (a d) + v z (a d)) * (v u (b d) + v z (b d)) *
      (v u (c d) + v z (c d)) = if d = t then 1 else 0 := by
    intro t
    obtain ⟨hab,hac,hbc,hs⟩ := hf t
    have hle := (triple_info (M := M) (P := P) t).2.2
    rw [hs] at hle
    simp [hab,hac,hbc] at hle
    have hpos := Nat.mul_pos (Nat.mul_pos (primeP (a t)).pos (primeP (b t)).pos)
      (primeP (c t)).pos
    obtain ⟨u,z,he⟩ := hC _ hpos (by simpa [mul_assoc] using hle)
    have coord (i : ↥P) : v u i + v z i = if i.val ∈ t.val then 1 else 0 := by
      dsimp only [v]
      rw [repr_coordinate hpos he, triple_value (primeP (a t)) (primeP (b t))
        (primeP (c t)) hab hac hbc, hs]
    refine ⟨u,z,?_⟩
    intro d
    rw [coord,coord,coord]
    exact distinguish (M := M) (P := P) t d _ _ _ (hf d).2.2.2
  have h := cube_bound a b c v w hl ht
  simpa only [Fintype.card_coe, L, T, Finset.card_sdiff_of_subset hP,
    Nat.primesLE_card_eq_primeCounting] using h

end Progression
