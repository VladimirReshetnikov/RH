import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesRoute

/-! Compute all records from the single series index s. The quotient
is the original exponential index, with the remainder selecting its
prefactor and words. Y supplies only the per-slot data. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesStride (p N J m R H : PTm n) := seriesWidth N (xiChoices p N J m) R H
ipra_subst seriesStride

def seriesCount (p N J m R H : PTm n) := H * seriesStride p N J m R H
ipra_subst seriesCount

def seriesRecord (p V D I W N A J B m R k r H Y s : PTm n) :=
  let T := seriesStride p N J m R H
  routedPack p V D I W N A J B m R k r (quo s T) (rem s T) (entry Y s)
ipra_subst seriesRecord

private def recordRaw : PTm 16 :=
  seriesRecord (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)
    (var 10) (var 11) (var 12) (var 13) (var 14) (var 15) (var 0)

private def recordBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 14 (var 1))) recordRaw

def seriesRecords (p V D I W N A J B m R k r H Y : PTm n) :=
  sequence recordBody (seriesCount p N J m R H)
    (pairVector 14 ![p,V,D,I,W,N,A,J,B,m,R,k,r,H,Y])

theorem series_record_at (p V D I W N A J B m R k r H Y s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s (seriesCount p N J m R H)) :
    Γ ⊢[PRAAx] entry (seriesRecords p V D I W N A J B m R k r H Y) s ≐
      seriesRecord p V D I W N A J B m R k r H Y s := by
  refine (sequence_decode _ hs).eqTrans
    ((subst_pairVector_eq (k := 14) recordRaw s ![p,V,D,I,W,N,A,J,B,m,R,k,r,H,Y]).eqTrans ?_)
  unfold recordRaw
  rw [subst_seriesRecord]
  simp only [Syn.subst_var]
  exact .eqRefl _

#print axioms series_record_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
