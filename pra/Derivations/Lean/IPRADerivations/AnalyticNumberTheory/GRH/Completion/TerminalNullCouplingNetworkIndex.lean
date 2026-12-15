import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBlockVector

/-! Recover the packed label and coefficient vector of a complete sparse term on the transposed network. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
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
open TerminalFillingKronecker (totalDegree substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def networkBlocks (a : FamilyNetwork n) (H b d A J L : PTm n) :=
  blocks a.p a.degree a.S H J (networkSeries a H b d A L) L

theorem network_count (a : FamilyNetwork n) (H b d A J L : PTm n) :
    Γ ⊢[PRAAx] count (networkBlocks a H b d A J L) ≐
      pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L) :=
  prefix_count _ _ _ _ _ _ _ _ _ (network_width a H b d A L) (le_refl _)

theorem network_index (a : FamilyNetwork n) (H b d A J L t w : PTm n)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L))) :
    Γ ⊢[PRAAx] exponent (networkBlocks a H b d A J L) t ≐
      wordIndex a.p J (networkChoices a b d A J L t w) L := by
  unfold wordIndex mass
  refine blocks_label a.p a.degree a.S H J (networkSeries a H b d A L)
    (a.Q*b*pw (succ d) (slotCount a.Q b)) t L _ hW (network_width a H b d A L) ?_ ht
  unfold blockLabels
  ipra_enter [hi] with [hW,ha,ht,hw] using [subst_labelRange,subst_repeatedCount,subst_slotCount,networkSeries,
      subst_selectedSeries,networkChoices,subst_enumerated,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,
      GradeBudget.tariffs,GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,
      transposeInput,subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,
      subst_unitTable,subst_volume,ReplaySource.replayTables,ReplaySource.subst_tables,
      ReplaySource.subst_powers,FamilyNetwork.directions,subst_radixNetwork,subst_tupleRadices,
      pw,subst_valueData,subst_entry,subst_factorLabels,subst_blockMap]
  ipra_scope i sh Δ shifting [H,b,d,A,J,L,t,w]
  exact network_power_label (ReplayLinear.extend a) H' b' d' A' J' L' t' w' i hW ha ht hw hi

theorem network_vector (a : FamilyNetwork n) (H b d A J L t : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hF : Γ ⊢[PRAAx] le one a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L))) :
    Γ ⊢[PRAAx] vector (networkBlocks a H b d A J L) t ≐
      bandProduct a.p a.degree a.S H (networkVectors a H b d A J L t) (repeatedCount a.p J L) :=
  blocks_vector a.p a.degree a.S H J (networkSeries a H b d A L) _ t L hp hF hW
    (network_width a H b d A L) ht

#print axioms network_count
#print axioms network_index
#print axioms network_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
