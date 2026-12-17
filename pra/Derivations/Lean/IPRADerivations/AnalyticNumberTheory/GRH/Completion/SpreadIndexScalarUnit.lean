import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexScalarImage

/-! For a rational scalar change of basis the preimage of the scaled
unit is given by division by the actual determinant. Its valuation
bound supplies the local integrality test even when the determinant
has factors away from the chosen prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral subst_integralMatrix)
open RationalDivision (multiply_divide_cancel rationalEq_recode)
open RationalGaussianEmbedding (embed_canonical embed_congr embed_equal embed_multiply)
open RationalPrimeValuation (nonzero ratio)
open TerminalIndexedAction (action)
open TerminalIndexedCompanion (unit integral_unit)
open TerminalIndexedMatrix (same symm refl compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_unit (p c F D m δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (nz : Γ ⊢[PRAAx] nonzero δ)
    (int : Γ ⊢[PRAAx] integral p (multiply (ratio p c zero) (RationalDivision.reciprocal δ)))
    (e : Γ ⊢[PRAAx] same (action F D m) (scaleMatrix δ m) m) :
    Γ ⊢[PRAAx] onUnit p (action F D m)
      (dilate (multiply (ratio p c zero) (RationalDivision.reciprocal δ)) (unit m) m) m (ratio p c zero) := by
  let a := ratio p c zero
  let b := multiply a (RationalDivision.reciprocal δ)
  have cancel := (multiply_commutative δ b).eqTrans (multiply_divide_cancel a δ nz)
  have product := (embed_multiply δ b).eqSymm.eqTrans
    ((embed_congr cancel).eqTrans (embed_equal _ _ (rationalEq_recode a)))
  have scalar := TerminalIndexedScale.combine _ _ _ m product
  have u := compose (refl (scaleMatrix b m) m) (TerminalLatticeMap.unit_matrix (Γ := Γ) m)
  have id := TerminalIndexedScale.combine _ _ _ m
    (GaussianReciprocalHorner.qmul_one_right _ (embed_canonical (Γ := Γ) b))
  have y := TerminalIndexedMatrix.trans (dilate_lift b (unit m) m) (TerminalIndexedMatrix.trans u id)
  refine .andI (TerminalIndexedColumn.restrict
    (symm (TerminalIndexedMatrix.trans (compose e y) scalar))) ?_
  have h := integral_dilate p b (unit m) m hp int (integral_unit p m hp)
  change Γ ⊢[PRAAx] integralFirst p (dilate b (unit m) m) m
  unfold integralFirst
  ipra_enter [hi] with [h,hm] using [subst_integralMatrix]
  exact TerminalIndexedLattice.at_cell _ _ _ _ _ h hi hm

#print axioms rational_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
