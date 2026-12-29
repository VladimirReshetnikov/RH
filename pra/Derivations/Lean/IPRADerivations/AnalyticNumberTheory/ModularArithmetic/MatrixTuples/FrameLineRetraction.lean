import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineCounts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalSelectors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # A retraction for a coordinate line and a second vector

If the j-th entry of Z is a unit and j differs from i, its inverse
times the j-th coordinate form sends Z to one and kills the i-th
basis column. Subtracting a multiple of this form from the i-th
coordinate form gives the other row of a left inverse of [eᵢ Z]. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t i j Z a : PTm n}

def lineFrame (p t i Z : PTm n) :=
  horizontal p t one (basisColumn p t i one) Z

def lineRetraction (p t i j Z a : PTm n) :=
  extendInverse p t one one (transpose p t one (basisColumn p t i one)) Z
    (transpose p t one (basisColumn p t j a))

ipra_subst lineFrame [subst_horizontal,subst_basisColumn]
ipra_subst lineRetraction [subst_extendInverse,subst_transpose,subst_basisColumn]

theorem lineFrame_lt (i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) :
    Γ ⊢[PRAAx] lt (lineFrame p t i Z) (size p t two) :=
  horizontal_lt (succ_eq_add_one one) (basisColumn_lt t i one hp) hz

theorem lineRetraction_lt (t i j Z a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (lineRetraction p t i j Z a) (size p two t) :=
  extendInverse_lt _ _ _ _ hp (succ_eq_add_one one)

theorem basisRow_value (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j t)
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] entry p one (mul p one t one (transpose p t one (basisColumn p t j a)) Z)
      zero zero ≐ rem (entry p t Z j zero * a) p := by
  have flip := transpose_dot t (transpose p t one Z) (basisColumn p t j a) hp
    (le_refl one) (le_refl one)
  ipra_rw [transpose_transpose hp hz] at flip using [subst_dot]
  refine (mul_at _ _ _ hp (le_refl one) (le_refl one)).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  exact flip.eqTrans ((dot_basis _ _ _ hp ha hj).eqTrans
    (congrMul (transpose_at _ hp (le_refl one) hj) (.eqRefl _)))

theorem lineRetraction_mul (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) (ne : Γ ⊢[PRAAx] neg (j ≐ i))
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) (ha : Γ ⊢[PRAAx] lt a p)
    (inv : Γ ⊢[PRAAx] rem (entry p t Z j zero * a) p ≐ one) :
    Γ ⊢[PRAAx] mul p two t two (lineRetraction p t i j Z a) (lineFrame p t i Z) ≐ unit p two := by
  have h := le_trans Common.one_le_two hp
  refine extendInverse_mul hp (succ_eq_add_one one) (basisColumn_lt t i one h) hz
    (basisColumn_retraction hp hi) ?_ ?_
  · exact unit_one_of_entry hp (mul_lt _ _ _ _ _ h) ((basisRow_value h hj hz ha).eqTrans inv)
  exact basisColumn_zero_of_entry hp hi ((transpose_at _ h (le_refl one) hi).eqTrans
    (basisColumn_other h ha hi ne))

theorem lineRetraction_prime (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) (ne : Γ ⊢[PRAAx] neg (j ≐ i))
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) (nz : Γ ⊢[PRAAx] le one (entry p t Z j zero)) :
    let a := PowerResidue.res (entry p t Z j zero) p one
    Γ ⊢[PRAAx] mul p two t two (lineRetraction p t i j Z a) (lineFrame p t i Z) ≐ unit p two :=
  lineRetraction_mul hp.andE₁ hi hj ne hz (PowerResidue.res_lt hp.andE₁)
    (prime_inverse_of_lt hp nz (entry_lt _ _ _ _ (le_trans Common.one_le_two hp.andE₁)))

#print axioms lineFrame_lt
#print axioms lineRetraction_lt
#print axioms basisRow_value
#print axioms lineRetraction_mul
#print axioms lineRetraction_prime

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
