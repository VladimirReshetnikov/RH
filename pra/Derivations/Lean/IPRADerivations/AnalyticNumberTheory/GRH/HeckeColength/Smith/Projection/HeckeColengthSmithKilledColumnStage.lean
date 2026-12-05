import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! Advance the bounded zero invariant for the same original column
through the actual paid elimination step. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnStage

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithColumnHistory (smithColumnLive subst_smithColumnLive)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField
  smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithKilledColumnTest (shiftTwo zeroColumnContext zero_column_row_bound zero_column_digit_bound
  zero_column_hyp smith_zero_column_intro smith_zero_column_reflect smith_zero_column_bit_at_width
  smithKilledColumn subst_smithKilledColumn)
open HeckeColengthSmithKilledColumns (smithZeroColumn)
open HeckeColengthSmithRunningKilled (monic_smith_paid_running_killed_step_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

set_option autoImplicit false
set_option maxHeartbeats 920000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Advance the literal missing-column invariant under the same original
paid determinant, on the same computed projection matrix. -/
theorem monic_smith_paid_killed_column_step (p D S A n U H W t j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithKilledColumn P C p cap A n U t j) →
    (Γ ⊢[PRAAx] smithKilledColumn P C p cap A n U (succ t) j) := by
  intro cap q C P input paid prev
  refine .impI ((smith_zero_column_reflect _ _ _ _).iffMpr ?_)
  have gone : neg (smithColumnLive P C p cap A n U (succ t) j) :: Γ ⊢[PRAAx]
      neg (smithColumnLive P C p cap A n U (succ t) j) := Prf.hyp0
  ipra_enter [hi0, hl] with [hpc := hpc.wk, hD := hD.wk, found := found.wk, live := live.wk,
    hj := hj.wk, input := input.wk, paid := paid.wk, prev := prev.wk, gone]
    using [cap, q, C, P, modulus, width, subst_smithStateField]
  exact monic_smith_paid_running_killed_step_at _ _ _ _ _ _ _ _ _ (var 1) _ (var 0)
    hpc hD found live hj input paid
    (.impI (smith_zero_column_bit_at_width _ _ _ _ _
      (smith_elimination_width_succ _ _ _ _ _ _ _ _ live).wk (prev.wk.impE Prf.hyp0)))
    gone
    (lt_congr (.eqRefl _)
      ((smith_elimination_width _ _ _ _ _ _ _ (succ _)).eqTrans
        ((monus_succ _ _).eqTrans (congrPred (smith_elimination_width _ _ _ _ _ _ _ _).eqSymm))) hi0)
    hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnStage
