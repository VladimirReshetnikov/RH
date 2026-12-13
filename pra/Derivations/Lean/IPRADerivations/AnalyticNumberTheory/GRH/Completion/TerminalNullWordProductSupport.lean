import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductLive

/-! Read the exact degree and price of a nonvanishing product from its output label. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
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
open MinorSubst (subst_volume)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

theorem live_row (H b d C J T m i : PTm n)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges) d)
    (live : Γ ⊢[PRAAx] neg (wordProduct a.p J (factorValues a H b d J T m) m ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let N := slotCount a.Q b
    Γ ⊢[PRAAx] pricedList d N C (entry (factorLabels a.p J T m) i)
      (entry (factorDegrees a.p J T m a.edges) i) (entry (factorGrades a.p J T m d N C) i)
      (pw a.p (entry J i)) := by
  dsimp only [pricedList]
  ipra_enter [hv] with [room,live,hi] using
    [subst_wordDegree,subst_wordProduct,factorValues,subst_mapBlocks,subst_valueData,
      FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,transposeInput,
      subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,subst_unitTable,subst_volume,
      ReplaySource.replayTables,ReplaySource.subst_tables,ReplaySource.subst_powers,FamilyNetwork.directions,
      subst_radixNetwork,subst_tupleRadices,tariffsAt,GradeBudget.tariffs,GradeBudget.subst_neighbors,
      GradeBudget.opposite,GradeBudget.subst_envelope,subst_table,subst_slotCount,subst_entry,pw,
      subst_factorLabels,subst_factorDegrees,subst_factorGrades]
  ipra_scope v sh Δ shifting [H,b,d,C,J,T,m,i]
  exact priced_factor (ReplayLinear.extend a) H' b' d' C' J' T' m' i' v room live hi hv

theorem live_word (H b d C J T m : PTm n)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges) d)
    (live : Γ ⊢[PRAAx] neg (wordProduct a.p J (factorValues a H b d J T m) m ≐ zero)) :
    let N := slotCount a.Q b
    Γ ⊢[PRAAx] pricedWord d N C (wordIndex a.p J T m) (wordDegree a.p J T m a.edges)
      (mass a.p J (factorGrades a.p J T m d N C) m) := by
  intro N
  refine priced_blocks_total a.p d N C J (factorLabels a.p J T m) (factorDegrees a.p J T m a.edges)
    (factorGrades a.p J T m d N C) m ?_ room
  unfold pricedBlocks N
  ipra_enter [hi] with [room,live] using
    [subst_wordDegree,subst_wordProduct,factorValues,subst_mapBlocks,subst_valueData,
      FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,transposeInput,
      subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,subst_unitTable,subst_volume,
      ReplaySource.replayTables,ReplaySource.subst_tables,ReplaySource.subst_powers,FamilyNetwork.directions,
      subst_radixNetwork,subst_tupleRadices,tariffsAt,GradeBudget.tariffs,GradeBudget.subst_neighbors,
      GradeBudget.opposite,GradeBudget.subst_envelope,subst_table,subst_slotCount,subst_entry,pw,
      subst_factorLabels,subst_factorDegrees,subst_factorGrades]
  ipra_scope i sh Δ shifting [H,b,d,C,J,T,m]
  exact live_row (ReplayLinear.extend a) H' b' d' C' J' T' m' i room live hi

#print axioms live_row
#print axioms live_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
