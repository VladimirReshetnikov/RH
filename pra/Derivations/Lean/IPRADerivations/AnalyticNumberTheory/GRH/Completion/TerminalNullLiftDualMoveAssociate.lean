import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveIndex

/-! Association holds for the encoded sparse lists themselves, including when a factor is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (count subst_count product subst_product product_count product_term product_exponent
  product_vector term subst_term vector subst_vector exponent subst_exponent)
open LiftSubst (make subst_make)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem make_ext (f g : PTm 2) (x y m k : PTm n) (e : Γ ⊢[PRAAx] m ≐ k)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      term (Syn.shift (make f m x)) (var 0) ≐ term (Syn.shift (make g k y)) (var 0))) :
    Γ ⊢[PRAAx] make f m x ≐ make g k y := by
  have a : Γ ⊢[PRAAx] make f m x ≐ make f k x := by ipra_rw [e] using [subst_make]
  refine a.eqTrans (congrPairT (.eqRefl _) ?_)
  refine packed_vectors_eq_of_entries k (sequence f k x) (sequence g k y) ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [e] using [subst_sequence]
  ipra_scope i sh Δ shifting [x,y,m,k]
  have b := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_make] at b
  ipra_rw [e] at b using [subst_term,subst_make]
  exact (entry_congr (snd_pair _ _).eqSymm (.eqRefl i)).eqTrans
    (b.eqTrans (entry_congr (snd_pair _ _) (.eqRefl _)))

theorem associate_entry (p F S H P Q R t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (ht : Γ ⊢[PRAAx] lt t (count P * count (product p F S H Q R))) :
    Γ ⊢[PRAAx] term (product p F S H (product p F S H P Q) R) t ≐
      term (product p F S H P (product p F S H Q R)) t := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left
    (le_trans (Common.one_le_succ _) ht))
  have a := div_mod_at (x := t) pos
  have rest := lt_congr (.eqRefl _) (product_count p F S H Q R) (Division.quo_lt_of_lt_mul pos ht)
  have pos' := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left
    (le_trans (Common.one_le_succ _) rest))
  have b := div_mod_at (x := quo t (count P)) pos'
  have e := a.andE₁.eqTrans (congrAdd (congrMul (.eqRefl _) b.andE₁) (.eqRefl _))
  refine (term_congr _ e).eqTrans (Prf.eqTrans ?_ (term_congr _ e).eqSymm)
  exact associate_at p F S H P Q R _ _ _ hp hF a.andE₂ b.andE₂ (Division.quo_lt_of_lt_mul pos' rest)

theorem associate (p F S H P Q R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] product p F S H (product p F S H P Q) R ≐
      product p F S H P (product p F S H Q R) := by
  refine make_ext _ _ _ _ _ _ ?_ ?_
  · ipra_rw [product_count p F S H P Q,product_count p F S H Q R]
    exact mul_assoc _ _ _
  · ipra_enter [ht] with [hp,hF] using [subst_prime,subst_count,subst_make,subst_product,LiftSubst.subst_params]
    ipra_scope t sh Δ shifting [p,F,S,H,P,Q,R]
    exact associate_entry p' F' S' H' P' Q' R' t hp hF ht

#print axioms make_ext
#print axioms associate_entry
#print axioms associate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
