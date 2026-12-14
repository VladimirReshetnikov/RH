import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPower

/-! Specialize powers by induction, tracking their exact homogeneous degree through every prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

theorem word_list_initial (p F S H X d U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    Γ ⊢[PRAAx] wordList p F S H X d U (initial p F₀ S₀ H₀) ≐ initial p F S H := by
  refine LiftDual.make_ext _ _ _ _ _ _ (count_make _ _ _) ?_
  ipra_enter [hi] with [hp,hF] using [subst_make,subst_prime,subst_count,subst_initial,
    subst_pairT,subst_unit,subst_liftPacket,SlotEvaluation.subst_point]
  ipra_scope i sh Δ shifting [p,F,S,H,F₀,S₀,H₀,X,d,U]
  have e := le_antisymm (Order.le_of_lt_succ hi) (zero_le i)
  have c : Δ ⊢[PRAAx] count (initial p' F₀' S₀' H₀') ≐ one := count_make _ _ _
  have z := lt_congr (.eqRefl _) c.eqSymm (le_refl one)
  refine (entry_congr (.eqRefl _) e).eqTrans (Prf.eqTrans ?_ (entry_congr (.eqRefl _) e.eqSymm))
  refine (word_term p' F' S' H' X' d' U' _ zero z).eqTrans (Prf.eqTrans ?_ (initial_term _ _ _ _).eqSymm)
  exact Common.congrPairT (.eqRefl _) ((SlotEvaluation.term_congr _ _ _ _ _ _ _
    (initial_term p' F₀' S₀' H₀').fstE).eqTrans (SlotEvaluation.empty _ _ _ _ _ _ _ hp hF))

theorem word_power (p F S H X d U P a k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (room : Γ ⊢[PRAAx] le (a*k) d)
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    Γ ⊢[PRAAx] homogeneous d U (power p F₀ S₀ H₀ P k) (a*k) ⋏
      wordList p F S H X d U (power p F₀ S₀ H₀ P k) ≐ power p F S H (wordList p F S H X d U P) k := by
  ipra_induct_upto k using [subst_homogeneous,subst_power,subst_wordList]
  · ipra_rw [mul_zero,power_zero,power_zero] using [subst_homogeneous,subst_wordList]
    exact .andI (homogeneous_initial _ _ _ _ _ _) (word_list_initial _ _ _ _ _ _ _ hp hF F₀ S₀ H₀)
  · ipra_step [ih,hi] with [hp,hF,h,room] using [subst_prime,subst_homogeneous,subst_power,subst_wordList]
    ipra_scope i sh Δ shifting [p,F,S,H,F₀,S₀,H₀,X,d,U,P,a]
    have step := le_congr (mul_succ _ _) (.eqRefl _) (le_trans (mul_le_mul_left a' hi) room)
    ipra_rw [power_succ,power_succ,mul_succ] using [subst_homogeneous,subst_wordList]
    refine .andI (homogeneous_product _ _ _ _ _ _ _ _ _ _ ih.andE₁ h step) ?_
    refine (word_list_product _ _ _ _ _ _ _ _ _ _ _ hp hF ih.andE₁ h step F₀' S₀' H₀').eqTrans ?_
    ipra_rw [ih.andE₂] using [subst_product]

#print axioms word_list_initial
#print axioms word_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
