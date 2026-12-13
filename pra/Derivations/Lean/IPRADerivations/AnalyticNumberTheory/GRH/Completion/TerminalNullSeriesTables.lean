import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesVector

/-! Compute a complete table for all indices of the series. Four
lookups in the original matrices supply a row of the replay data. -/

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

def spotRow (p N J m R k H G Z C U s : PTm n) :=
  let T := seriesStride p N J m R H
  spotVectors p N J m R k (quo s T) (rem s T) G Z C U
ipra_subst spotRow

private def rowRaw : PTm 12 :=
  spotRow (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    (var 9) (var 10) (var 11) (var 0)

private def spotBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 10 (var 1))) rowRaw

def spotTables (p N J m R k H G Z C U : PTm n) :=
  sequence spotBody (seriesCount p N J m R H) (pairVector 10 ![p,N,J,m,R,k,H,G,Z,C,U])

theorem spot_table_at (p N J m R k H G Z C U s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s (seriesCount p N J m R H)) :
    Γ ⊢[PRAAx] entry (spotTables p N J m R k H G Z C U) s ≐ spotRow p N J m R k H G Z C U s := by
  refine (sequence_decode _ hs).eqTrans
    ((subst_pairVector_eq (k := 10) rowRaw s ![p,N,J,m,R,k,H,G,Z,C,U]).eqTrans ?_)
  unfold rowRaw
  rw [subst_spotRow]
  simp only [Syn.subst_var]
  exact .eqRefl _

def tableReads (Y G Z C U a z j : PTm n) :=
  (entry (fstT (fstT Y)) j ≐ tableItem G a z) ⋏
  (entry (sndT (fstT Y)) j ≐ tableItem Z a z) ⋏
  (entry (fstT (sndT Y)) j ≐ tableItem C a z) ⋏
  entry (sndT (sndT Y)) j ≐ tableItem U a z
ipra_subst tableReads

theorem spot_reads (p N J m R k i t G Z C U Y j : PTm n)
    (hy : Γ ⊢[PRAAx] Y ≐ spotVectors p N J m R k i t G Z C U)
    (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] tableReads Y G Z C U (spotSlot p N J m R i t j) (spotDegree p N J m R k i t j) j := by
  have a := (congrFst hy).eqTrans (fst_pair _ _)
  have b := (congrSnd hy).eqTrans (snd_pair _ _)
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (entry_congr ((congrFst a).eqTrans (fst_pair _ _)) (.eqRefl _)).eqTrans
      (spot_vector_at p N J m R k i t G j hj)
  · exact (entry_congr ((congrSnd a).eqTrans (snd_pair _ _)) (.eqRefl _)).eqTrans
      (spot_vector_at p N J m R k i t Z j hj)
  · exact (entry_congr ((congrFst b).eqTrans (fst_pair _ _)) (.eqRefl _)).eqTrans
      (spot_vector_at p N J m R k i t C j hj)
  · exact (entry_congr ((congrSnd b).eqTrans (snd_pair _ _)) (.eqRefl _)).eqTrans
      (spot_vector_at p N J m R k i t U j hj)

#print axioms spot_table_at
#print axioms spot_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
