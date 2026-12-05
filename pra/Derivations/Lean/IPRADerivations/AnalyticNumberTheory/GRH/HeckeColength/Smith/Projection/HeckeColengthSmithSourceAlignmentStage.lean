import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPaidStage
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithRunningAlignment

/-! The exact active projection property is a bounded invariant and
advances using the original determinant payment. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentStage

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueMatrixRelation (matrixEntryContext shiftThree matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound matrix_entry_hyp)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField smithState)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithMatrixMinimum
  (smithMatrixCells smithMatrixMinimum subst_smithMatrixCells subst_smithMatrixMinimum)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithRunningAlignment (monic_smith_running_alignment_step_at)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree subst_activeColumnsAgree
  activeColumnsAgreeBit subst_activeColumnsAgreeBit active_columns_agree_intro active_columns_agree_reflect)
open HeckeColengthSmithSourceColumns (smithColumnPrefix subst_smithColumnPrefix)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Test the actual basis projection against the current active source matrix. -/
def smithSourceAlignmentBit (P C p H A n U t : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U t
  let B := smithBasisPrefix P C p H A n U t
  let cols := smithColumnPrefix P C p H A n U t
  let orig := residueMatrixProductRect P C B A n n
  activeColumnsAgreeBit (modulus P) (width P) (smithStateField state 0) orig cols (smithStateField state 1)

ipra_subst smithSourceAlignmentBit [subst_activeColumnsAgreeBit, subst_smithBasisPrefix, subst_smithElimination,
  subst_smithColumnPrefix, subst_smithStateField, subst_residueMatrixProductRect, modulus, width, subst_fstT, subst_sndT]

private theorem agree_at_width (Q d M origin cols x y : PTm k) (w : Γ ⊢[PRAAx] x ≐ y)
    (old : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M origin cols x ≐ one) :
    Γ ⊢[PRAAx] activeColumnsAgree Q d M origin cols y := by
  have eq : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M origin cols y ≐ activeColumnsAgreeBit Q d M origin cols x := by
    ipra_congr (activeColumnsAgreeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl Q, .eqRefl d, .eqRefl M, .eqRefl origin, .eqRefl cols, w.eqSymm]
  exact (active_columns_agree_reflect Q d M origin cols y).iffMp (eq.eqTrans old)

private theorem next_width_eq_pred (P C p H A n U t : PTm k) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U (succ t)) 1 ≐
      pred (smithStateField (smithElimination P C p H A n U t) 1) :=
  (smith_elimination_width P C p H A n U (succ t)).eqTrans
    ((monus_succ n t).eqTrans (congrPred (smith_elimination_width P C p H A n U t).eqSymm))

/-- The original determinant payment and the prior active projection
certificate imply the next computed certificate. The basis and its
column word are both read directly from their literal recurrences. -/
theorem monic_smith_paid_source_alignment_step (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U t ≐ one) →
    (Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U (succ t) ≐ one) := by
  intro cap q C P input paid prev
  have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
  refine (active_columns_agree_reflect _ _ _ _ _ _).iffMpr ?_
  ipra_enter [hj0, hi0, hl] with [hpc, hD, found, live, guards, prev]
    using [cap, q, C, P, modulus, width, subst_smithStateField]
  exact congrAp2 remF
    (monic_smith_running_alignment_step_at _ _ _ _ _ _ _ _ (var 1) (var 2) (var 0) hpc hD found live
      guards.andE₂ guards.andE₁
      (agree_at_width _ _ _ _ _ _ _ (smith_elimination_width_succ _ _ _ _ _ _ _ _ live) prev)
      (lt_congr (.eqRefl _) (next_width_eq_pred _ _ _ _ _ _ _ _) hi0)
      (lt_congr (.eqRefl _) (next_width_eq_pred _ _ _ _ _ _ _ _) hj0) hl)
    (.eqRefl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentStage
