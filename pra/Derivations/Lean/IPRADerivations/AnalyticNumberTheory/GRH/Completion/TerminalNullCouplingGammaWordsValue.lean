import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGammaWords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLettersTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGamma

/-! Summing the monomials of the source list gives the routed coupling
in every lift coordinate, including when the source range is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weighted_vector_at coordinateBody)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gamma_words_cell (p F S H X d Q b m T k B u l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] siteMap T B Q) (hk : Γ ⊢[PRAAx] lt k d)
    (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    let P := wordList p F S H X d (volume Q b m) (gammaWords d Q b m T k)
    Γ ⊢[PRAAx] inst2 (coordinateBody weights vectors) u (pairT (pairT P one) l) ≐
      inst2 originGammaBody u (sourceRowsData p F S H X b m T k l) := by
  intro P
  have hit := lt_congr (.eqRefl _) (gamma_words_count d Q b m T k).eqSymm hu
  have partner := gamma_partner_lt Q b m T B u perm hu
  refine (coordinate_at P one u l).eqTrans ((mul_eq_of_left_one (pw_base_one _)).eqTrans ?_)
  refine Prf.eqTrans ?_ (origin_gamma_at _ _ _ _ _ _ _ _ _ _ _).eqSymm
  refine entry_congr ((word_vector _ _ _ _ _ _ _ _ _ hit).eqTrans ?_) (.eqRefl _)
  refine (SlotEvaluation.term_congr _ _ _ _ _ _ _ (gamma_words_exponent _ _ _ _ _ _ _ hu)).eqTrans ?_
  exact letter_term _ _ _ _ _ _ _ _ _ _ hp hF hu partner hk

theorem gamma_words (p F S H X d Q b m T k B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] siteMap T B Q) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] homogeneous d (volume Q b m) (gammaWords d Q b m T k) (k+one) ⋏
      wordValue p F S H X d (volume Q b m) (gammaWords d Q b m T k) ≐ gammaValue p F S H X Q b m T k := by
  refine .andI (gamma_words_homogeneous _ _ _ _ _ _ _ perm hk) ?_
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hF,perm,hk] using [subst_prime,subst_siteMap,subst_gammaValue,
    subst_wordValue,subst_volume,subst_gammaWords]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (gamma_value_at _ _ _ _ _ _ _ _ _ _ _ hl).eqSymm)
  refine congrAp2 remF ?_ (.eqRefl _)
  ipra_rw [word_count,gamma_words_count]
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hu] with [hp,hF,perm,hk] using [subst_prime,subst_siteMap,subst_wordList,
    subst_volume,subst_gammaWords,subst_sourceRowsData,subst_pairT]
  exact gamma_words_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF perm hk hu

#print axioms gamma_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
