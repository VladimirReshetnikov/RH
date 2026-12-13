import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteSpacedSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationExpansion

/-! At each stored index, absorb the spacing into the sample and read the signed coefficient modulo the prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalFiniteSum (sum)
open HeckeColengthResidueSums (weightedVector)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon filling_polynomial_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem spaced_basis (q J W A d t j : PTm n) (room : Γ ⊢[PRAAx] lt (W*d) J)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] value J (inst2 shiftCell j (shiftData q J W A d zero)) t ≐ pw (pw t W) j := by
  ipra_rw [shift_cell q J W A d zero j,zero_add j] using [subst_value,
    HeckeColengthResidueUnitSearch.subst_coordinateVector]
  exact (value_basis _ _ _ (lt_of_le_of_lt (mul_le_mul_left W (Order.le_of_lt_succ hj)) room)).eqTrans
    (pw_pow _ _ _).eqSymm

theorem spaced_term (p k J W F b r t j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (room : Γ ⊢[PRAAx] lt (W * fillingHorizon F b r) J)
    (hj : Γ ⊢[PRAAx] lt j (succ (fillingHorizon F b r))) :
    let P := fillingPolynomial F b r
    let d := fillingHorizon F b r
    let x := shiftData (pw p k) J W P d zero
    Γ ⊢[PRAAx] qAgrees p k
      (visibleNat (inst2 shiftWeight j x * value J (inst2 shiftCell j x) t))
      (inst2 SourceEvaluation.body j (SourceEvaluation.data P d (visibleNat (pw t W)))) := by
  intro P d x
  have left := (visible_congr (Γ := Γ) (congrMul (shift_weight (pw p k) J W P d zero j)
    (spaced_basis (pw p k) J W P d t j room hj))).eqTrans (visible_mul _ _)
  have right := (SourceEvaluation.body_at (Γ := Γ) P d (visibleNat (pw t W)) j).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (SourceEvaluation.natural_power _ _))
  refine q_agree_congr left.eqSymm right.eqSymm ?_
  refine q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp) ?_ (q_agree_self _ _ hp)
  exact q_agree_trans hp (q_agree_symm hp (visible_remainder _ _ _ _ hp (.eqRefl _)))
    (MinorLift.coefficient_residue p k F b r j hp)

#print axioms spaced_basis
#print axioms spaced_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
