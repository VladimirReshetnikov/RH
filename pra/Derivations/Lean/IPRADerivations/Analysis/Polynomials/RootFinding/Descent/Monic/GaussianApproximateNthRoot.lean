import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalPowerDifferencePolynomial
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicApplications
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-! # Approximate nth roots of Gaussian rationals

The monic descent clock runs on X^N − y at tolerance 1/Q. The input
radius is used only to bound the output and may be zero. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianApproximateNthRoot

open_ipra
open GaussianMonicApplications (approximateRoot subst_approximateRoot approximate_root)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (canonical)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalLowerOrder (lower_upper_order power_lower)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance)
open GaussianRationalPowerDifferencePolynomial
  (polynomial subst_polynomial polynomial_length monic evaluation)
open GaussianRationalReciprocal (power powerF bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N y M Q : PTm n}

def radical (N y Q : PTm n) : PTm n :=
  approximateRoot (polynomial (pred N) y) N one Q

ipra_subst radical [subst_approximateRoot, subst_polynomial]

theorem radical_canonical (N y Q : PTm n) :
    Γ ⊢[PRAAx] canonical (radical N y Q) :=
  GaussianDescentClock.iterate_canonical _ _ _ _

theorem radical_distance (y : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] distanceBounded (power (radical N y Q) N) y one Q := by
  have degree := (Common.pos_of_one_le hN).eqSymm
  have len := (polynomial_length (Γ := Γ) (pred N) y).eqTrans (congrSucc degree)
  have root := approximate_root _ N one Q hN len (monic _ _) (le_refl one) hQ
  have value := (evaluation (Γ := Γ) (pred N) y (radical N y Q)).eqTrans
    (qsub_congr (congrAp2 powerF degree (.eqRefl _)) (.eqRefl y))
  exact bound_congr value (.eqRefl _) (.eqRefl _) root.andE₂

private theorem disk {z : PTm n} (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] bounded (power z N) (one + M) one) :
    Γ ⊢[PRAAx] bounded z (M + two) one := by
  ipra_rcases RationalArgmin.total (Γ := Γ) (qnormSq z) (squaredTolerance (M + two) one)
    as inside | outside with [hN,h]
  · exact inside
  · have lo := lower_congr (.eqRefl _) (.eqRefl _) (pw_base_one N)
      (power_lower z (M + two) one N (le_refl one) outside)
    have hi := lower_upper_order _ _ _ _ _ (le_refl one) (le_refl one) lo h
    have grow := le_congr (pw_one _) (.eqRefl _)
      (pw_le_pw_exp (le_trans Common.one_le_two (le_add_left two M)) hN)
    exact not_succ_le_self (one + M) _
      (le_congr (by ipra_ring) (.eqRefl _) (le_trans grow (le_congr (Common.mul_one_right _) (Common.mul_one_right _) hi)))

theorem radical_bounded (hN : Γ ⊢[PRAAx] le one N) (hy : Γ ⊢[PRAAx] bounded y M one)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (radical N y Q) (M + two) one :=
  disk hN (norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hQ (radical_distance y hN hQ)) hy)

#print axioms radical
#print axioms subst_radical
#print axioms radical_canonical
#print axioms radical_distance
#print axioms radical_bounded

end LeanProofs.IPRA.Analysis.GaussianApproximateNthRoot
