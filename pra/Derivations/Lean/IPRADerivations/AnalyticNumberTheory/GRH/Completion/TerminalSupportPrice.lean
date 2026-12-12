import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassPrice

/-! The integer sum of the dyadic Euclidean radii is compared
directly with the coefficient budget. One logarithmic unit
covers the change to the rational coordinate sum. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportPrice

open_ipra
open LeanProofs.IPRA.Analysis
open EffectiveIndexLogarithm (log_two_le_one)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply_monotone order_of_representations)
open RationalConvexSecants (scale multiply_natural_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalRateCeiling (top bottom paid fits under)
open TerminalRateMargin (cap)
open TerminalRateProduct (product change_scale)
open TerminalRestrictedMass (size)
open TerminalSupportMass (count bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (J Y : PTm n) := ZT.ofNat (J*succ Y)-ZT.ofNat one

def test (U m i X k J Y : PTm n) :=
  le (count U m i X k*bottom J (exponent J Y)) (top J (exponent J Y)*unit k)

theorem twice (J Y : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] rationalLE (scale two (cap J (exponent J Y)))
      (cap J (ZT.ofNat (J*succ (succ Y)))) := by
  let z := exponent J Y
  let a := ZT.ofNat (J*succ (succ Y))
  have twoLog : Γ ⊢[PRAAx] under two one one (ZT.ofNat one) :=
    .andI (.andI Common.one_le_two (le_refl one)) log_two_le_one
  have shifted : Γ ⊢[PRAAx] under two one J (ZT.ofNat J) :=
    change_scale (le_refl one) hJ twoLog (by
      apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one]
      ring)
  have p := paid J z hJ
  have charge : Γ ⊢[PRAAx] under (two*top J z) (one*bottom J z) J a :=
    change_scale hJ hJ (product hJ shifted p) (by
      apply ZT.derive
      simp only [z,a,exponent,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
      ipra_simps
      ring)
  have price := fits _ _ _ _ hJ charge
  have exactPrice : Γ ⊢[PRAAx] le (two*top J z*bottom J a) (top J a*bottom J z) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (one_mul _)) price
  have d := (paid J a hJ).andE₁.andE₂
  refine order_of_representations _ _ _ _ _ _
    (multiply_natural_representation two _ _ _ (normalize_preserves_value (ZT.ofNat (top J z)) _ p.andE₁.andE₂))
    (normalize_preserves_value (ZT.ofNat (top J a)) _ d) p.andE₁.andE₂ d ?_
  ipra_zle sl exactPrice

theorem cover (U m i X k J Y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] test U m i X k J Y) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (cap J (ZT.ofNat (J*succ (succ Y)))) := by
  have p := (paid J (exponent J Y) hJ).andE₁.andE₂
  refine transitive (bound U m i X k)
    (transitive (multiply_monotone _ _ _ (natCode_nonnegative two) ?_) (twice J Y hJ))
  refine order_of_representations _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat (count U m i X k)) _ (unit_positive k))
    (normalize_preserves_value (ZT.ofNat (top J (exponent J Y))) _ p) (unit_positive k) p ?_
  unfold test at h
  ipra_zle sl h

#print axioms twice
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportPrice
