import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldCount

/-! Regroup the flat product of selected coordinates by powered blocks. Only pointwise equality of the selected entries is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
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
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesRow (p F J T X w i : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (entry (Syn.shift J) (Syn.shift i))) ⟶
    let s := repeatedCount (Syn.shift p) (Syn.shift J) (Syn.shift i) + var 0
    entry (entry (Syn.shift T) s) (digit (Syn.shift F) (Syn.shift w) s) ≐
      occurrence (Syn.shift X) (Syn.shift i) (var 0))
ipra_subst matchesRow [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_digit,subst_repeatedCount,subst_occurrence]

def matchesFactors (p F J T X w L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    matchesRow (Syn.shift p) (Syn.shift F) (Syn.shift J) (Syn.shift T) (Syn.shift X) (Syn.shift w) (var 0))
ipra_subst matchesFactors [Syn.subst_shift,Syn.shift_subst,subst_matchesRow]

theorem weight_step (p F J T X w i : PTm n)
    (h : Γ ⊢[PRAAx] matchesRow p F J T X w i) :
    Γ ⊢[PRAAx] wordWeight F T (repeatedCount p J (succ i)) w ≐
      wordWeight F T (repeatedCount p J i) w * entryProduct (entry X i) (pw p (entry J i)) := by
  refine (SumTactics.prod_split_of_eq wordWeightBody (repeated_count_succ _ _ _)).eqTrans
    (congrMul (.eqRefl _) ?_)
  refine prod_congr_bounded (offB wordWeightBody) degreeBody _ _ _ ?_
  ipra_enter [hv] using [subst_entry,subst_repeatedCount,subst_pairT]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((word_weight_at _ _ _ _).eqTrans ?_)
  rw [degree_body_at]
  exact h.allOpen.wk.impE hv

theorem weights_regroup (p F J T X w L : PTm n)
    (h : Γ ⊢[PRAAx] matchesFactors p F J T X w L) :
    Γ ⊢[PRAAx] wordWeight F T (repeatedCount p J L) w ≐
      entryProduct (blockMap blockProduct p J X L) L := by
  let Z := blockMap blockProduct p J X L
  suffices aux : ∀ (m : PTm n), (Γ ⊢[PRAAx] le m L) →
      (Γ ⊢[PRAAx] wordWeight F T (repeatedCount p J m) w ≐ entryProduct Z m) from aux L (le_refl _)
  intro m hm
  unfold Z
  ipra_induct_upto m using [subst_wordWeight,subst_repeatedCount,subst_entryProduct,subst_blockMap]
  · unfold repeatedCount wordWeight entryProduct
    ipra_rw [sum_zero,prod_zero,prod_zero]
  · ipra_step [ih,hi] with [hm] using [subst_wordWeight,subst_repeatedCount,subst_entryProduct,
      subst_blockMap,subst_matchesFactors]
    have pos := le_trans hi hm
    have row := h.allOpen.wk.wk.impE pos
    ipra_rw [entry_product_succ,block_product_at _ _ _ _ _ pos,← ih]
    exact weight_step _ _ _ _ _ _ _ row

#print axioms weight_step
#print axioms weights_regroup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
