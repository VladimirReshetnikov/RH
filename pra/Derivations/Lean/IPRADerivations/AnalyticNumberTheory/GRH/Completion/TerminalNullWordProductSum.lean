import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralSum

/-! Clear the entire filtered rational sum in iPRA at the allowance of its output label. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (gradesAt transposeInput tariffsAt)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor_positive)
open RationalIntegerNormalization (subst_normalize)
open TerminalFillingKronecker (substitutedExponent)
open ReplayLinear (needed)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open MinorSubst (subst_volume)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_sum_integral (a : FamilyNetwork n) (H b D I C d j V L : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (valid : Γ ⊢[PRAAx] validWords a.p a.Q a.r b a.degree V L) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (wordSum a H b D d j V L)) := by
  refine scaled_sum_integral wordBody a.p (needed a b D I d j) L (wordInput a H b D d j V) hp ?_
  ipra_enter [hi] with [hp,hI,sc,hb,perm,lim,valid] using
    [subst_prime,TerminalJetExponential.subst_scales,subst_validWords,subst_slotCount,
      GaussianRationalSyntheticBounds.subst_natCode,wordInput,subst_wordData,networkDataAt,
      needed,ReplayLinear.due,TerminalJetChain.subst_charge,subst_degreeCounts,
      FamilyNetwork.permutation,subst_routes,FamilyNetwork.limited,subst_boundedEdges,
      FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,gradesAt,ReplayLinear.subst_padded,
      ReplayLinear.residual,GradeBudget.labels,GradeBudget.subst_grades,MinorBudget.rows,subst_table,
      MinorBudget.net,subst_networkData,tariffsAt,GradeBudget.tariffs,GradeBudget.subst_neighbors,
      GradeBudget.opposite,GradeBudget.subst_envelope,transposeInput,subst_flipMatrix,ReplayLinear.network,
      ReplayLinear.subst_coefficients,unitInput,subst_unitTable,subst_volume,ReplaySource.replayTables,
      ReplaySource.subst_tables,ReplaySource.subst_powers,FamilyNetwork.directions,
      subst_radixNetwork,subst_tupleRadices,pw,subst_valueData]
  ipra_scope i sh Δ shifting [H,b,D,I,C,d,j,V]
  exact word_integral_at (ReplayLinear.extend a) H' b' D' I' C' d' j' V' i hp hI sc hb perm lim
    (valid_word_at _ _ _ _ _ _ _ _ valid hi)

#print axioms word_sum_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
