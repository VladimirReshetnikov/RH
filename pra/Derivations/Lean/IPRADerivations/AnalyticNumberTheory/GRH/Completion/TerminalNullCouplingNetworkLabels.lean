import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBlockLabel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFactors

/-! Verify the width and the selected exponent in every powered block of the transposed network. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

theorem widths_selected (p F S H M d N Q b m E U A L : PTm n) :
    Γ ⊢[PRAAx] sameWidth (selectedSeries p F S H M d N Q b m E U A L) (Q*b*pw (succ d) N) L := by
  unfold sameWidth
  ipra_enter [hi] using [subst_selectedSeries]
  ipra_rw [selected_series_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi] using [subst_count]
  exact coupled_count _ _ _ _ _ _ _ _ _ _ _ _

theorem network_width (a : FamilyNetwork n) (H b d A L : PTm n) :
    Γ ⊢[PRAAx] sameWidth (networkSeries a H b d A L) (a.Q*b*pw (succ d) (slotCount a.Q b)) L :=
  widths_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem network_power_label (a : FamilyNetwork n) (H b d A J L t w i : PTm n)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L)))
    (hi : Γ ⊢[PRAAx] lt i L) :
    let V := networkSeries a H b d A L
    let X := factorLabels a.p J (networkChoices a b d A J L t w) L
    Γ ⊢[PRAAx] powerLabel a.p a.degree a.S H J V (a.Q*b*pw (succ d) (slotCount a.Q b)) t i ≐
      entry (blockMap blockGrade a.p J X L) i := by
  intro V X
  refine Prf.eqTrans ?_ (block_grade_at _ _ _ _ _ hi).eqSymm
  refine power_label_fold a.p a.degree a.S H (entry V i) (a.Q*b*pw (succ d) (slotCount a.Q b)) t
    (repeatedCount a.p J i) (entry X i) (pw a.p (entry J i)) hW
    (same_width_at _ _ _ _ (network_width a H b d A L) hi) ?_
  unfold X V
  ipra_enter [hv] with [ha,ht,hw,hi] using [subst_labelRange,subst_repeatedCount,subst_slotCount,networkSeries,
      subst_selectedSeries,networkChoices,subst_enumerated,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,
      GradeBudget.tariffs,GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,
      transposeInput,subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,
      subst_unitTable,subst_volume,ReplaySource.replayTables,ReplaySource.subst_tables,
      ReplaySource.subst_powers,FamilyNetwork.directions,subst_radixNetwork,subst_tupleRadices,
      pw,subst_valueData,subst_entry,subst_factorLabels]
  ipra_scope v sh Δ shifting [H,b,d,A,J,L,t,w,i]
  let a' := ReplayLinear.extend a
  ipra_rw [network_series_at a' H' b' d' A' L' i' hi] using [subst_exponent]
  exact (factor_label_at _ _ _ _ _ _ hi hv).eqTrans
    (enumerated_atom a' H' b' d' A' J' L' t' w' i' v ha ht hw hi hv).andE₁

#print axioms widths_selected
#print axioms network_width
#print axioms network_power_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
