import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteCap
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover

/-! # An absolute value bound from a comparison after scaling

When a positive factor is known only after multiplication by a positive
scale, keep the scale in the denominator. The other factor can have
either sign, and the comparison requires no extra rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalL1 (scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply represents)
open RationalDivision (positive positive_represents)
open RationalRepresentations (represents_self represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c v U V : PTm n}

theorem abs_ratio_bound (ha : Γ ⊢[PRAAx] positive a) (hc : Γ ⊢[PRAAx] positive c)
    (h : Γ ⊢[PRAAx] rationalLE (multiply c a) b) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf a)*absCross c b) (absCross b c*denominatorOf a) := by
  have prod : Γ ⊢[PRAAx] represents (multiply c a)
      (ZT.ofNat (zabs (numeratorOf c)*zabs (numeratorOf a))) (denominatorOf c*denominatorOf a) := by
    refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
      (represents_multiply _ _ _ _ _ _ (positive_represents hc) (positive_represents ha))
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  have e := comparison_to_cleared _ _ _ _ _ _ prod (scalar_abs_represents b _ _ (represents_self b))
    (transitive h (le_abs b))
  unfold absCross
  exact le_congr (by ipra_ring) (by ipra_ring) e

theorem absolute_cap_of_scaled (ha : Γ ⊢[PRAAx] positive a) (hc : Γ ⊢[PRAAx] positive c)
    (h : Γ ⊢[PRAAx] rationalLE (multiply c a) b)
    (test : Γ ⊢[PRAAx] absoluteCap (absCross b c) (absCross c b) v U V) :
    Γ ⊢[PRAAx] absoluteCap (zabs (numeratorOf a)) (denominatorOf a) v U V := by
  have leq := abs_ratio_bound ha hc h
  apply Common.mul_cancel_le (absCross_positive b (RationalDivision.positive_nonzero hc))
  unfold absoluteCap at test
  ipra_le 𝔞 (zabs (numeratorOf v)*V)*sl leq + 𝔞 (denominatorOf a)*sl test

theorem covered_cap_of_scaled (ha : Γ ⊢[PRAAx] positive a) (hc : Γ ⊢[PRAAx] positive c)
    (h : Γ ⊢[PRAAx] rationalLE (multiply c a) b)
    (test : Γ ⊢[PRAAx] absoluteCap (absCross b c) (absCross c b) v U V) :
    Γ ⊢[PRAAx] absoluteCap (RationalPositiveCover.top a) (RationalPositiveCover.bottom a) v U V := by
  have p := RationalPositiveCover.positive_parts (RationalDivision.positive_nonzero ha)
  unfold absoluteCap
  ipra_rw [p.andE₁,p.andE₂]
  exact absolute_cap_of_scaled ha hc h test

#print axioms covered_cap_of_scaled
#print axioms abs_ratio_bound
#print axioms absolute_cap_of_scaled

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
