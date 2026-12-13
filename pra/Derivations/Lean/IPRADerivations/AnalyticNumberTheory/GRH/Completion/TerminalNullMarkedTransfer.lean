import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedCombination

/-! Evaluating a columnwise combination of the integer table agrees with
forming the same weighted sum of the evaluated rows. The equality includes
every padding coordinate in the larger ambient residue algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (w f : PTm 2) (p F S H J b v A B N L x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le L (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J*L) F)
    (rows : Γ ⊢[PRAAx] rowCombination w f p F S H J b v A B N L x)

include hp hb hl fit rows

theorem evaluate_combination_at (l : PTm n) (atF : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (evaluateRows p F S H J b v A B N L) l ≐
      entry (weightedVector w f (pw p (succ H)) F N x) l := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine .eqTrans ?_ (weighted_vector_at w f _ _ _ _ _ atF).eqSymm
  ipra_by_cases slot : coefficientSlot (pw p J) L l with *
  · refine (evaluate_rows_inside p F S H J b v B N L hp hb hl fit A l slot).eqTrans
      (weighted_combo w f _ A B N _ x l hq ?_).eqSymm
    ipra_enter [hi] with [hp,hb,hl,fit,rows,slot] using [Fermat.subst_prime,subst_coefficientSlot,subst_rowCombination]
    ipra_scope i sh Δ shifting [p,F,S,H,J,b,v,B,N,L,l]
    have read := row_combination_at w f _ _ _ _ _ _ _ _ _ _ _ _ i rows hi
    exact .andI read.andE₁ ((entry_congr read.andE₂ (.eqRefl l')).eqTrans
      (evaluate_row_inside p' F' S' H' J' b' v' B' N' L' hp hb hl fit i l' slot))
  · refine (evaluate_rows_outside p F S H J b v B N L hp hb hl fit A l atF slot).eqTrans
      (weighted_off w f _ N x l ?_).eqSymm
    ipra_enter [hi] with [hp,hb,hl,fit,atF,rows,slot] using [Fermat.subst_prime,subst_coefficientSlot,subst_rowCombination]
    ipra_scope i sh Δ shifting [p,F,S,H,J,b,v,B,N,L,l]
    exact (entry_congr (row_combination_at w f _ _ _ _ _ _ _ _ _ _ _ _ i rows hi).andE₂ (.eqRefl l')).eqTrans
      (evaluate_row_outside p' F' S' H' J' b' v' B' N' L' hp hb hl fit i l' atF slot)

theorem evaluate_combination :
    Γ ⊢[PRAAx] evaluateRows p F S H J b v A B N L ≐ weightedVector w f (pw p (succ H)) F N x := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [atF] with [hp,hb,hl,fit,rows] using [Fermat.subst_prime,subst_evaluateRows,
    subst_weightedVector,subst_rowCombination]
  exact evaluate_combination_at w f _ _ _ _ _ _ _ _ _ _ _ _ hp hb hl fit rows _ atF

#print axioms evaluate_combination_at
#print axioms evaluate_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
