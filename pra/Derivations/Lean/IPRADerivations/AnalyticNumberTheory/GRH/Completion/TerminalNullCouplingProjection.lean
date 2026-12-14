import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRaw

/-! Summing the raw numerators over a coordinate word recovers the corresponding coordinate of the selected lift product at full precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2140000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem raw_network_projection (a : FamilyNetwork n) (H b d A J L R c B l t : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L))) :
    let K := repeatedCount a.p J L
    let Y := basisWeights a.p a.degree a.S H K B l
    let V := networkCatalogue a b d A J L R c Y
    let T := networkVectors a H b d A J L t
    Γ ⊢[PRAAx] rem (rawSum a.p (networkDataAt a H b d) V Y t (pw a.degree K)) (pw a.p (succ H)) ≐
      entry (liftMul a.p a.degree a.S H B (bandProduct a.p a.degree a.S H T K)) l := by
  dsimp only
  refine Prf.eqTrans ?_ (basis_product a.p a.degree a.S H (repeatedCount a.p J L)
    B (networkVectors a H b d A J L t) l hp (le_trans (Common.one_le_succ _) hl) hl)
  refine congrAp2 remF (sum_congr_bounded rawCell projectionCell _ _ _ ?_) (.eqRefl _)
  ipra_enter [hw] with [ha,ht] using [subst_labelRange,subst_repeatedCount,subst_slotCount,networkVectors,networkSeries,
      subst_flatVectors,subst_selectedSeries,factorValues,networkChoices,subst_enumerated,
      subst_mapBlocks,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,
      GradeBudget.tariffs,GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,
      transposeInput,subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,
      subst_unitTable,subst_volume,ReplaySource.replayTables,ReplaySource.subst_tables,
      ReplaySource.subst_powers,FamilyNetwork.directions,subst_radixNetwork,subst_tupleRadices,
      pw,subst_valueData,subst_entry,networkCatalogue,subst_catalogue,subst_basisWeights,
      subst_rawData,networkDataAt,subst_pairT]
  ipra_scope w sh Δ shifting [H,b,d,A,J,L,R,c,B,l,t]
  exact raw_network_cell (ReplayLinear.extend a) H' b' d' A' J' L' R' c' _ t' w ha ht hw

#print axioms raw_network_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
