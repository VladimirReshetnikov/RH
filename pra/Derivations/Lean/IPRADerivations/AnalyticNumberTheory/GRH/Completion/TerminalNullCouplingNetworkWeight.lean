import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWeight

/-! The numerator product used in the word estimate is exactly the weight in the coordinate expansion of the selected vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 2240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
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

def networkProduct (a : FamilyNetwork n) (H b d A J L t w : PTm n) :=
  let X := factorValues a H b d J (networkChoices a b d A J L t w) L
  entryProduct (blockMap blockProduct a.p J X L) L

theorem network_weight (a : FamilyNetwork n) (H b d A J L t w : PTm n)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L))) :
    Γ ⊢[PRAAx] wordWeight a.degree (networkVectors a H b d A J L t) (repeatedCount a.p J L) w ≐
      networkProduct a H b d A J L t w := by
  refine weights_regroup a.p a.degree J (networkVectors a H b d A J L t)
    (factorValues a H b d J (networkChoices a b d A J L t w) L) w L ?_
  unfold matchesFactors matchesRow
  ipra_enter [hi,hv] with [ha,ht,hw] using [subst_labelRange,subst_repeatedCount,subst_slotCount,networkVectors,networkSeries,
      subst_flatVectors,subst_selectedSeries,factorValues,networkChoices,subst_enumerated,
      subst_mapBlocks,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,
      GradeBudget.tariffs,GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,
      transposeInput,subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,
      subst_unitTable,subst_volume,ReplaySource.replayTables,ReplaySource.subst_tables,
      ReplaySource.subst_powers,FamilyNetwork.directions,subst_radixNetwork,subst_tupleRadices,
      pw,subst_valueData,subst_entry]
  exact network_factor_at (ReplayLinear.extend (ReplayLinear.extend a)) _ _ _ _ _ _ _ _ _ _ ha ht hw hi hv

#print axioms network_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
