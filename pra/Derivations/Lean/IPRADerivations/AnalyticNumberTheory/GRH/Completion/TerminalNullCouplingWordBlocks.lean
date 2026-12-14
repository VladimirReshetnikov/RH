import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBoundSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldEvaluation

/-! Track the full source degree and value through the ordered list of coupling powers. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coupling_prefix_le (p E J i L : PTm n) (h : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] le (couplingTotal p E J i) (couplingTotal p E J L) := by
  have e := (congrAp2 (sumF couplingBody) (eq_add_of_le h) (.eqRefl (pairT p (pairT E J)))).eqTrans
    (sum_split _ _ _ _)
  exact le_congr (.eqRefl _) e.eqSymm (le_add_right _ _)

theorem word_value_power (p F S H X d U P a k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (room : Γ ⊢[PRAAx] le (a*k) d)
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    Γ ⊢[PRAAx] wordValue p F S H X d U (power p F₀ S₀ H₀ P k) ≐
      liftPower p F S H (wordValue p F S H X d U P) k := by
  unfold wordValue
  ipra_rw [(word_power _ _ _ _ _ _ _ _ _ _ hp hF h room F₀ S₀ H₀).andE₂] using [subst_eval]
  exact eval_power _ _ _ _ _ _ _ hp hF

theorem word_blocks (p F S H X d U E J V Y L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (room : Γ ⊢[PRAAx] le (couplingTotal p E J L) d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      homogeneous (Syn.shift d) (Syn.shift U) (entry (Syn.shift V) (var 0))
        (pw (Syn.shift p) (entry (Syn.shift E) (var 0)) + one) ⋏
      wordValue (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
        (Syn.shift X) (Syn.shift d) (Syn.shift U) (entry (Syn.shift V) (var 0)) ≐
        entry (Syn.shift Y) (var 0)))
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    Γ ⊢[PRAAx] homogeneous d U (blocks p F₀ S₀ H₀ J V L) (couplingTotal p E J L) ⋏
      wordValue p F S H X d U (blocks p F₀ S₀ H₀ J V L) ≐
        poweredValues p F S H (unit (liftPacket p F S H)) J Y L := by
  unfold blocks
  ipra_induct_upto L using [subst_homogeneous,subst_wordValue,subst_couplingTotal,
    subst_blockExpansion,subst_initial,subst_poweredValues,subst_unit,subst_liftPacket]
  · unfold couplingTotal
    ipra_rw [block_expansion_zero,sum_zero,powered_values_zero] using [subst_homogeneous,subst_wordValue]
    refine .andI (homogeneous_initial _ _ _ _ _ _) ?_
    unfold wordValue
    ipra_rw [word_list_initial _ _ _ _ _ _ _ hp hF F₀ S₀ H₀] using [subst_eval]
    exact eval_initial _ _ _ _ _ hp
  · ipra_step [ih,hi] with [hp,hF,room] using [subst_prime,subst_homogeneous,subst_wordValue,
      subst_couplingTotal,subst_blockExpansion,subst_initial,subst_poweredValues,subst_unit,subst_liftPacket]
    ipra_scope i sh Δ shifting [p,F,S,H,F₀,S₀,H₀,X,d,U,E,J,V,Y]
    have bound := le_trans (coupling_prefix_le p' E' J' _ _ hi) room
    have step := le_congr (coupling_total_succ _ _ _ _) (.eqRefl _) bound
    have last := h.allOpen.wk.wk.impE hi
    have hk := le_trans (le_add_left _ _) step
    have powerH := (word_power p' F' S' H' X' d' U' _ _ _ hp hF last.andE₁ hk F₀' S₀' H₀').andE₁
    ipra_rw [block_expansion_succ,coupling_total_succ,powered_values_succ] using
      [subst_homogeneous,subst_wordValue]
    refine .andI (homogeneous_product _ _ _ _ _ _ _ _ _ _ ih.andE₁ powerH step) ?_
    refine (word_value_product _ _ _ _ _ _ _ _ _ _ _ hp hF ih.andE₁ powerH step F₀' S₀' H₀').eqTrans ?_
    refine product_congr _ _ _ ih.andE₂ ((word_value_power _ _ _ _ _ _ _ _ _ _ hp hF last.andE₁ hk F₀' S₀' H₀').eqTrans ?_)
    ipra_rw [last.andE₂] using [subst_liftPower]

#print axioms coupling_prefix_le
#print axioms word_value_power
#print axioms word_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
