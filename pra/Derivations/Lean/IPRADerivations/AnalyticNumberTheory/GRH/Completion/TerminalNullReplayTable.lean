import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftHeight

/-! Store the replayed directions at every height in the same monic quotient. Index zero is present so a column can use its actual height as the lookup index. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def replayRows (p F S H m J U M K A B E N r s h : PTm n) :=
  (siteAt U M K A B E r s).replayedRows p F S H m J N h
ipra_subst replayRows [siteAt,Site.replayedRows,Site.replayAt,Site.tests,Site.fees,Site.columns,
  subst_replayBasis,subst_liftMatrix,subst_matrix,subst_edgePrices,subst_rightFactor,subst_oppositeList,
  subst_incidentFlags,subst_incidentExponents,subst_entry]

private def replayBody : PTm 2 :=
  let data := sndT (sndT (var 1))
  let z := fstT data
  let w := sndT data
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  replayRows (fstT p) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT (var 1)))
    (fstT (sndT w)) (sndT p) (sndT (sndT w)) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (sndT (sndT (sndT z))) (fstT (var 1)) (var 0)

def replayTable (p F S H m J U M K A B E N r s : PTm n) :=
  sequence replayBody (succ N) (pairT s (pairT H (networkData p F S m J U M K A B E N r)))
ipra_subst replayTable

theorem replay_table_at (p F S H m J U M K A B E N r s h : PTm n) (hh : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] entry (replayTable p F S H m J U M K A B E N r s) h ≐
      replayRows p F S H m J U M K A B E N r s h := by
  refine (sequence_decode replayBody (Order.lt_succ_of_le hh)).eqTrans ?_
  ipra_eval [replayBody,networkData,siteData,subst_replayRows]

#print axioms replay_table_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
