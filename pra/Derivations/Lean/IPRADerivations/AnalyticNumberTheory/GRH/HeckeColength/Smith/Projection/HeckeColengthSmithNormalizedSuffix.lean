import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffix

/-! The first column of every live trailing principal square of the
literal normalized projection is cleared below its actual pivot. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedSuffix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueSuffix (residueSquareSuffix subst_residueSquareSuffix residue_square_suffix_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithElimination (smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection subst_smithNormalizedProjection
  monic_smith_paid_normalized_subdiagonal_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Read the exact first-column vanishing guard for any bounded trailing
principal square of the actual normalized source projection. -/
theorem monic_smith_paid_normalized_suffix_clear (p D S A n U H W o m : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (size : Γ ⊢[PRAAx] le (o+succ m) n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let d := width P
    let N := smithNormalizedProjection P C p cap A n U
    let B := residueSquareSuffix N o (succ m)
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] clearedOutsidePivot B m zero zero d) := by
  intro cap q C P d N B input paid
  ipra_enter [rowLive, rowAway, hl] with [hpc, hD, found, size, input, paid]
    using [cap, q, C, P, d, N, B, modulus, width]
  have rowPositive := (Order.lt_or_gt_of_ne rowAway).orE
    (lt_irrefl (var 1) _ (lt_of_lt_of_le Prf.hyp0 (zero_le (var 1)))) Prf.hyp0
  exact (entry_congr ((residue_square_suffix_at _ _ (succ _) (var 1) zero rowLive
      (Order.lt_succ_of_le (zero_le _))).eqTrans
      (entry_congr (.eqRefl _) (add_zero _))) (.eqRefl (var 0))).eqTrans
    (monic_smith_paid_normalized_subdiagonal_zero_at _ _ _ _ _ _ _ _ (_ + var 1) _ (var 0)
      hpc hD found (lt_congr (add_zero _) (.eqRefl _) (add_lt_left _ rowPositive))
      (lt_of_lt_of_le (add_lt_left _ rowLive) size) input paid hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedSuffix
