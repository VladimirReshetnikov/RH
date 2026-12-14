import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrefactor

/-! Reading the singleton exponent list gives precisely its source monomial.
The product with the unit certifies that every coordinate is already reduced,
even if the input vectors are arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at
  packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (weighted_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_constant_product (q T F P A B z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] count P ≐ succ zero) (he : Γ ⊢[PRAAx] exponent P zero ≐ zero)
    (hv : Γ ⊢[PRAAx] vector P zero ≐ productVector q T F A B) :
    Γ ⊢[PRAAx] eval q F P z ≐ productVector q T F A B := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hc,he,hv] using
    [subst_eval,subst_productVector,subst_count,subst_exponent,subst_vector]
  ipra_scope l sh Δ shifting [q,T,F,P,A,B,z]
  have coord := product_vector_at q' T' F' A' B' l hl
  refine (weighted_vector_at weights vectors q' F' (count P') (pairT P' z') l hl).eqTrans
    (Prf.eqTrans ?_ coord.eqSymm)
  refine Prf.eqTrans ?_ (Division.rem_idempotent (Common.pos_of_one_le hq))
  refine congrAp2 remF ?_ (.eqRefl _)
  ipra_rw [hc,sum_succ',sum_zero,zero_add,coordinate_at,he,pw_zero,one_mul,hv,coord]
    using [subst_entry]

theorem single_homogeneous (d U r k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d U r k) :
    Γ ⊢[PRAAx] homogeneous d U (single r zero) k := by
  apply homogeneous_of
  ipra_enter [hi] with [w] using [subst_count,subst_single,subst_degreeWord,subst_exponent]
  have oneTerm := lt_congr (.eqRefl _) (count_single _ _) hi
  have z := le_antisymm (Order.le_of_lt_succ oneTerm) (zero_le _)
  ipra_rw [z,single_exponent] using [subst_degreeWord,subst_exponent]
  exact w

theorem word_single (p F S H X d U r k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (w : Γ ⊢[PRAAx] degreeWord d U r k) :
    Γ ⊢[PRAAx] homogeneous d U (single r zero) k ⋏
      wordValue p F S H X d U (single r zero) ≐ SlotEvaluation.term p F S H X (succ d) U r := by
  refine .andI (single_homogeneous d U r k w) ?_
  let T := liftPacket p F S H
  let P := wordList p F S H X d U (single r zero)
  let M := SlotEvaluation.term p F S H X (succ d) U r
  have reduced : Γ ⊢[PRAAx] liftMul p F S H (unit T) M ≐ M :=
    SlotEvaluation.unit_fold factor p F S H U _ hp hF
  have fields := lift_fields (Γ := Γ) p F S H
  have align : Γ ⊢[PRAAx] eval (modulus T) (width T) P one ≐ eval (pw p (succ H)) F P one := by
    ipra_rw [fields.andE₁,fields.andE₂] using [subst_eval]
  have hi : Γ ⊢[PRAAx] lt zero (count (single r zero)) :=
    le_congr (.eqRefl one) (count_single r zero).eqSymm (le_refl one)
  refine align.eqSymm.eqTrans (Prf.eqTrans ?_ reduced)
  refine eval_constant_product _ _ _ P _ _ one (lift_positive p F S H hp)
    ((word_count _ _ _ _ _ _ _ _).eqTrans (count_single _ _))
    (word_exponent _ _ _ _ _ _ _ _ _ hi) ?_
  refine (word_vector _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ reduced.eqSymm)
  unfold M
  ipra_rw [single_exponent] using [SlotEvaluation.subst_term]

#print axioms eval_constant_product
#print axioms single_homogeneous
#print axioms word_single

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
