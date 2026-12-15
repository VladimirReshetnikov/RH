import IPRADerivations.Algebra.DividedPowers.KummerAddition

/-! # Consecutive multiples and the two binary steps

Start with zero and the identity. Each new term has the previous
term as its known difference with the identity. Uniqueness allows
any two representatives with consecutive positive indices to be
used in the odd step. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

open PowerSeries

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {a : R}
  {f g : PowerSeries R} {r : ℕ}

theorem consecutive (a : R) (r : ℕ) :
    ∃ f g : PowerSeries R, HorizontalSeries a ((r : R)^2) f ∧
      HorizontalSeries a (((r+1 : ℕ) : R)^2) g ∧ relation (C a) f g X = 0 := by
  induction r with
  | zero =>
    refine ⟨0, X, ?_, ?_, ?_⟩
    · constructor <;> simp
    · simpa using horizontal_identity a
    · rw [swap, origin]
  | succ r ih =>
    obtain ⟨f, g, hf, hg, rel⟩ := ih
    have id : HorizontalSeries a ((1 : R)^2) X := by simpa using horizontal_identity a
    have nz : ((r+1 : ℕ) : R) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (r+1))
    obtain ⟨w, hw, root, _⟩ := addition hg id (by exact_mod_cast Nat.succ_ne_zero r)
      one_ne_zero nz ((rotate ..).symm.trans rel) hf.origin
      (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hf.tangent])
    refine ⟨g, w, hg, ?_, ?_⟩
    · rwa [Nat.cast_succ]
    · rw [rotate, swap, rotate, rotate]
      exact root

theorem double (hf : HorizontalSeries a ((r : R)^2) f) (pos : 0 < r) :
    ∃ w : PowerSeries R, HorizontalSeries a (((2*r : ℕ) : R)^2) w ∧
      (1 - f^2)^2 * w = H (C a) f := by
  have nz : (r : R) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have sum : (r : R) + r ≠ 0 := by rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨w, hw, _, eq, _⟩ := addition hf hf nz nz sum (z := 0)
    (by simp [relation]) (by simp) (by simp)
  rw [add_zero, diagonal, ← sq] at eq
  exact ⟨w, by rw [two_mul, Nat.cast_add]; exact hw, eq⟩

theorem adjacent (hf : HorizontalSeries a ((r : R)^2) f)
    (hg : HorizontalSeries a (((r+1 : ℕ) : R)^2) g) (pos : 0 < r) :
    relation (C a) f g X = 0 ∧
    ∃ w : PowerSeries R, HorizontalSeries a (((2*r+1 : ℕ) : R)^2) w ∧
      (1 - f*g)^2 * w * X = (f-g)^2 := by
  have nz : (r : R) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have next : ((r+1 : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  obtain ⟨u, v, hu, hv, rel⟩ := consecutive a r
  rw [hu.unique hf (pow_ne_zero _ nz), hv.unique hg (pow_ne_zero _ next)] at rel
  have sum : (r : R) + ((r+1 : ℕ) : R) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨w, hw, _, _, prod⟩ := addition hf hg nz next sum rel constantCoeff_X
    (by rw [Nat.cast_succ, sub_add_eq_sub_sub, sub_self]; simp)
  refine ⟨rel, w, ?_, prod⟩
  rwa [show 2*r+1 = r+(r+1) by omega, Nat.cast_add]

#print axioms consecutive
#print axioms double
#print axioms adjacent

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
