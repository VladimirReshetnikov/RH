import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceAppend

/-! Each induction step appends exactly one local retained filling,
so the value of the common row gains one site factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialProduct (scalarBody scalar_column_at fillingValue subst_fillingValue
  fillingPolynomial subst_fillingPolynomial filling_polynomial_value)
open GaussianRationalHorner (evaluate subst_evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atBlock (T D B w b z s : PTm n) :=
  fillingValue (block T D B w s) b (MinorSite.count D s) z
ipra_subst atBlock [MinorSite.subst_count]

def atRow (T D B w b z k : PTm n) :=
  fillingValue (combined T D B w k) b (width D k) z
ipra_subst atRow

theorem at_zero (T D B w b z : PTm n) :
    Γ ⊢[PRAAx] atRow T D B w b z zero ≐ GaussianRationalSyntheticDivision.qone := by
  unfold atRow
  ipra_rw [width_zero D] using [subst_fillingValue]
  exact product_zero _ _

theorem at_succ (T D B w b z k : PTm n) :
    Γ ⊢[PRAAx] atRow T D B w b z (succ k) ≐
      qmul (atRow T D B w b z k) (atBlock T D B w b z k) := by
  unfold atRow atBlock
  ipra_rw [width_succ D k,combined_succ T D B w k,(combined_length T D B w k).eqSymm,
    (block_length T D B w k).eqSymm] using [subst_fillingValue]
  exact append_value _ _ _ _

#print axioms at_zero
#print axioms at_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
