import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRowResidue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProjectionIndex

/-! # Move one diagonal row certificate along the common residue -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (subst_hcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_hcat integer_zero integer_identity subst_integerRect)
open RationalLatticeBox (rectKey)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {g u h t k f X Y q p : PTm n}

theorem RationalIntegralPlane.integer_negative_projection (N : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) :
    Γ ⊢[PRAAx] integerRect
      (negativeProjection N (monus g one*h) (g*h) h (t*h)) h (u*h) := by
  have rank : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := by
    have e := (eq_add_of_le pos).eqTrans (add_comm _ _)
    exact (congrMul e (.eqRefl h)).eqTrans (by ipra_ring)
  have width : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  unfold negativeProjection
  ipra_rw [width,rank,add_assoc (monus g one*h) h h] using [subst_integerRect,subst_hcatMat]
  exact integer_hcat (integer_hcat (integer_zero _ _)
    (integer_hcat (integer_identity h) (integer_scale N (integer_identity h)))) (integer_zero _ _)

namespace PairedDiscriminants.EntryCongruence

open RationalIntegralPlane (negativeProjection integer_negative_projection)

def atMotion (a : EntryCongruence n) (Y X N g t u f q p : PTm n) :=
  let h := two*f
  let d := u*h
  let B := negativeProjection N (monus g one*h) (g*h) h (t*h)
  a.shiftTop (step B Y X h d q p) d h f q

theorem at_motion (a : EntryCongruence n) (N : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (hm : Γ ⊢[PRAAx] le one (q*p)) :
    let h := two*f
    let d := u*h
    (Γ ⊢[PRAAx] integerMatrix X d) → (Γ ⊢[PRAAx] integerMatrix Y d) →
    (Γ ⊢[PRAAx] rectKey Y d d (q*p) ≐ rectKey X d d (q*p)) →
    (Γ ⊢[PRAAx] a.check (projectionRows X N g t h d) d (h+f) f q) →
    (Γ ⊢[PRAAx] (a.atMotion Y X N g t u f q p).check (projectionRows Y N g t h d) d (h+f) f q) := by
  intro h d ix iy eq ok
  have dim : Γ ⊢[PRAAx] f+f ≐ h := by unfold h; ipra_ring
  exact check_residue dim hm ix iy (integer_negative_projection N pos size) eq ok

#print axioms RationalIntegralPlane.integer_negative_projection
#print axioms at_motion

end PairedDiscriminants.EntryCongruence
end LeanProofs.IPRA.Analysis
