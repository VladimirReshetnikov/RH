import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Levels

/-!
# Gauss profiles for different powers on a common grid

Passing to Uᵃ preserves coefficient valuations. Moving down from h
to h−v increases the Gauss slope, so the last minimizing index can only
decrease. Thus one total degree at the original level pays for all
the rows, even when their exponents have different p-parts.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (cof_not_dvd)
open CyclotomicMatrix (coefficients coefficients_at data subst_data gauss last subst_last)
open private CyclotomicMatrix.compare_gauss from
  IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixSpecialization
open PrimePowerGauss (denom denom_pos)
open RationalCyclotomicLattice (action subst_action unit_gauge)
open RationalMatrixHorner (input integral integral_at subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h h' N x j G r L : PTm n}

private theorem same_values (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (a : Γ ⊢[PRAAx] integral input p m N x) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      valEq (inst2 (coefficients input) (var 0) (Syn.shift (data p (turn p U m j) m H x)))
        (valAdd (Syn.shift valZero)
          (inst2 (coefficients input) (var 0) (Syn.shift (data p U m H x))))) := by
  ipra_enter [hi] with [hp,s,a,hj] using [subst_prime,subst_action,subst_integral,subst_valEq,
    subst_inst2,subst_data,subst_turn,subst_valAdd,subst_valZero]
  ipra_rw [coefficients_at,coefficients_at] using [subst_valEq,subst_valAdd]
  exact valEq_trans (unit_gauge hp s (cof_not_dvd hp.andE₁ (Common.pos_of_one_le hj)) (integral_at a hi))
    (valEq_symm (valAdd_zero_left _))

theorem turn_profile (h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral input p m N x)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] valEq (gauss input p (turn p U m j) m H x N one (denom p h))
      (gauss input p U m H x N one (denom p h)) ⋏
      last input p (turn p U m j) m H x N h ≐ last input p U m H x N h := by
  have e := same_values hp s a hj
  exact .andI (valEq_trans (gaussVal_shift_const _ _ _ _ _ _ _ hN e) (valAdd_zero_left _))
    (gaussMaxIdx_shift_const _ _ _ _ _ _ _ hN valZero_isFin e)

theorem lower_index (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] le h' h)
    (f : Γ ⊢[PRAAx] valIsFin (gauss input p U m H x N one (denom p h))) :
    Γ ⊢[PRAAx] le (last input p U m H x N h') (last input p U m H x N h) := by
  have d := mul_le_mul_left (pred p) (pw_le_pw_exp (le_trans Common.one_le_two hp) b)
  ipra_cases lt_or_eq_of_le d as [lt,eq] with [hp,f]
  · exact le_trans (gaussMaxIdx_le_gaussMinIdx_of_slope_lt _ _ _ _ _ _
      (denom_pos h hp) (denom_pos h' hp) f (lt_congr (one_mul _).eqSymm (one_mul _).eqSymm lt))
      (gaussMinIdx_le_gaussMaxIdx _ _ _ _ _)
  · unfold last denom
    ipra_rw [eq] using [subst_gaussMaxIdx]
    exact le_refl _

theorem down_profile (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral input p m N x)
    (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (b : Γ ⊢[PRAAx] le L (down p h j)) (f : Γ ⊢[PRAAx] valIsFin G)
    (t : Γ ⊢[PRAAx] valLE (gauss input p U m H x N r L) G) :
    Γ ⊢[PRAAx] valLE (gauss input p (turn p U m j) m H x N one (denom p (down p h j))) G ⋏
      le (last input p (turn p U m j) m H x N (down p h j)) (last input p U m H x N h) := by
  have e := turn_profile (down p h j) hp s hN a hj
  have c := down_le p h j (Γ := Γ)
  have g := valLE_trans (CyclotomicMatrix.compare_gauss hp hr hL (le_trans b c) _ _ _ _ _ _) t
  exact .andI (valLE_trans e.andE₁.andE₁ (valLE_trans (CyclotomicMatrix.compare_gauss hp hr hL b _ _ _ _ _ _) t))
    (le_congr e.andE₂.eqSymm (.eqRefl _) (lower_index hp.andE₁ c (valIsFin_of_valLE_fin g f)))

#print axioms turn_profile
#print axioms lower_index
#print axioms down_profile

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
