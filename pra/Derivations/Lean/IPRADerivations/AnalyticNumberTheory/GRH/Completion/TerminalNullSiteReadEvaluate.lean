import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotColumn

/-! Evaluate a vector in an ordinary variable and read the basis vectors as powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient : PTm 2 := entry (var 1) (var 0)

def value (F A z : PTm n) := VectorGrid.value coefficient F A z
ipra_subst value [VectorGrid.subst_value]

theorem value_at (A z l : PTm n) :
    Γ ⊢[PRAAx] inst2 (VectorGrid.monomial coefficient) l (pairT z A) ≐ entry A l * pw z l := by
  refine (SourceEvaluation.monomial_at _ _ _ _).eqTrans ?_
  simp only [coefficient,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem value_basis (F i z : PTm n) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] value F (coordinateVector F i) z ≐ pw z i := by
  refine (isolate_term _ _ i _ hi ?_).eqTrans ((value_at _ _ _).eqTrans ?_)
  · ipra_enter [hl,ne] using [subst_coordinateVector]
    exact (value_at _ _ _).eqTrans (mul_eq_zero_of_left
      ((coordinate_vector_at _ _ _ hl).eqTrans (eqb_of_ne ne)))
  · exact (congrMul ((coordinate_vector_at _ _ _ hi).eqTrans (eqb_of_eq (.eqRefl i)))
      (.eqRefl _)).eqTrans (one_mul _)

theorem value_zero (F A z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ entry (Syn.shift A) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] value F A z ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hl] using [subst_pairT]
  exact (value_at _ _ _).eqTrans (mul_eq_zero_of_left (h.allOpen.wk.impE hl))

#print axioms value_at
#print axioms value_basis
#print axioms value_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
