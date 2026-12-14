import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordProductTerm

/-! Specialization of all occurrences commutes with multiplying two homogeneous lists within the degree budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1620000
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

theorem word_list_product (p F S H X d U P Q a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (g : Γ ⊢[PRAAx] homogeneous d U Q b)
    (room : Γ ⊢[PRAAx] le (a+b) d)
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    Γ ⊢[PRAAx] wordList p F S H X d U (product p F₀ S₀ H₀ P Q) ≐
      product p F S H (wordList p F S H X d U P) (wordList p F S H X d U Q) := by
  refine Prf.eqSymm (LiftDual.make_ext _ _ _ _ _ _ ((product_count p F₀ S₀ H₀ P Q).eqTrans
    (congrMul (word_count p F S H X d U P).eqSymm (word_count p F S H X d U Q).eqSymm)).eqSymm ?_)
  ipra_enter [hi] with [hp,hF,h,g,room] using
    [subst_make,subst_product,subst_homogeneous,subst_count,subst_prime,subst_wordList,subst_params,
     SlotEvaluation.subst_point,subst_pairT]
  ipra_scope i sh Δ shifting [p,F,S,H,F₀,S₀,H₀,X,P,Q,d,U,a,b]
  have hit := lt_congr (.eqRefl _) (product_count p' F₀' S₀' H₀' P' Q') hi
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hit))
  have pair := div_mod_at (x := i) pos
  have sel := Division.quo_lt_of_lt_mul pos hit
  have e := word_product_term p' F' S' H' X' d' U' P' Q' a' b' _ _ hp hF h g room pair.andE₂ sel F₀' S₀' H₀'
  apply Prf.eqSymm
  exact (entry_congr (.eqRefl _) pair.andE₁).eqTrans
    (e.eqTrans (entry_congr (.eqRefl _) pair.andE₁.eqSymm))

theorem word_value_product (p F S H X d U P Q a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (g : Γ ⊢[PRAAx] homogeneous d U Q b)
    (room : Γ ⊢[PRAAx] le (a+b) d)
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    Γ ⊢[PRAAx] wordValue p F S H X d U (product p F₀ S₀ H₀ P Q) ≐
      liftMul p F S H (wordValue p F S H X d U P) (wordValue p F S H X d U Q) := by
  unfold wordValue
  ipra_rw [word_list_product _ _ _ _ _ _ _ _ _ _ _ hp hF h g room F₀ S₀ H₀] using [subst_eval]
  exact eval_product _ _ _ _ _ _ _ hp hF

#print axioms word_list_product
#print axioms word_value_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
