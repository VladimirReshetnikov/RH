import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexUnitTests

/-! Promote a local exponent a to any larger effective allowance c.
The new coordinates are exactly the old ones multiplied by p^(c-a).
The same operation works on the scalar unit and on a whole lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow integral_multiply
  subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalPrimeValuation (ratio subst_ratio)
open TerminalIndexedColumn (restrict)
open TerminalIndexedMatrix (same lift mul compose symm refl subst_mul subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slack (p a c : PTm n) := ratio p (monus c a) zero
ipra_subst slack [subst_ratio]

theorem integral_slack (p a c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (slack p a c) := by
  unfold slack ratio
  ipra_rw [pw_zero p] using [RationalIntegerNormalization.subst_normalize,
    RationalDeterminantPrimeIntegral.subst_integral]
  exact TerminalLocalCoefficient.integer _ _ hp

theorem fill (p a c m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] le a c) :
    Γ ⊢[PRAAx] same (mul (scaleMatrix (slack p a c) m) (scaleMatrix (ratio p a zero) m) m)
      (scaleMatrix (ratio p c zero) m) m := by
  have e : Γ ⊢[PRAAx] multiply (slack p a c) (ratio p a zero) ≐ ratio p c zero := by
    refine (TerminalIndexedRatio.add p (monus c a) zero a zero hp).eqTrans ?_
    ipra_rw [add_comm (monus c a) a,(eq_add_of_le h).eqSymm,zero_add (zero : PTm n)]
      using [subst_ratio]
  exact TerminalIndexedScale.combine _ _ _ _ ((embed_multiply _ _).eqSymm.eqTrans (embed_congr e))

theorem integral_dilate (p q U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] integral p q)
    (hu : Γ ⊢[PRAAx] integralMatrix p U m) :
    Γ ⊢[PRAAx] integralMatrix p (dilate q U m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hq,hu] using [Fermat.subst_prime,subst_integralMatrix,
    RationalDeterminantPrimeIntegral.subst_integral,subst_dilate]
  exact TerminalLocalCoefficient.transfer _ (dilate_entry _ _ _ _ _ hi hj)
    (integral_multiply _ _ _ hp hq (TerminalIndexedLattice.at_cell _ _ _ _ _ hu hi hj))

theorem enlarge_inside (p a c D B U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le a c) (src : Γ ⊢[PRAAx] inside p (ratio p a zero) D B U m) :
    Γ ⊢[PRAAx] inside p (ratio p c zero) D B (dilate (slack p a c) U m) m := by
  let q := slack p a c
  refine .andI (integral_dilate p q U m hp (integral_slack p a c hp) src.andE₁) ?_
  have b := compose (refl D m) (scaled_coordinates (Γ := Γ) B q U m)
  have d := commute_scale (Γ := Γ) D q (mul (lift B m) (lift U m) m) m
  have e := compose (refl (scaleMatrix q m) m) src.andE₂
  have f := symm (TerminalIndexedMatrix.assoc (Γ := Γ) (scaleMatrix q m)
    (scaleMatrix (ratio p a zero) m) (lift B m) m)
  have g := compose (fill p a c m hp h) (refl (lift B m) m)
  have i := TerminalIndexedMatrix.trans b d
  have j := TerminalIndexedMatrix.trans e f
  exact TerminalIndexedMatrix.trans (TerminalIndexedMatrix.trans i j) g

theorem enlarge_unit (p a c D Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le a c) (src : Γ ⊢[PRAAx] onUnit p D Y m (ratio p a zero)) :
    Γ ⊢[PRAAx] onUnit p D (dilate (slack p a c) Y m) m (ratio p c zero) := by
  let q := slack p a c
  have b := compose (refl D m) (dilate_lift q Y m (Γ := Γ))
  have d := commute_scale (Γ := Γ) D q (lift Y m) m
  have e := TerminalIndexedColumn.compose (scaleMatrix q m) src.andE₁
  have f := restrict (symm (fill p a c m hp h))
  have t := restrict (symm (TerminalIndexedMatrix.trans b d))
  refine .andI (TerminalIndexedColumn.join (TerminalIndexedColumn.join f e) t) ?_
  have y := src.andE₂
  have z := integral_slack p a c hp
  unfold integralFirst
  ipra_enter [hi] with [hp,z] using [Fermat.subst_prime,
    RationalDeterminantPrimeIntegral.subst_integral,subst_dilate,subst_slack]
  have hm := le_trans (Common.one_le_succ _) hi
  exact TerminalLocalCoefficient.transfer _ (dilate_entry _ _ _ _ zero hi hm)
    (integral_multiply _ _ _ hp z (y.allOpen.wk.impE hi))

#print axioms enlarge_inside
#print axioms enlarge_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
