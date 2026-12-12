import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductor

/-! Pass from a single nonnegative frequency to any pair of power
basis indices. The proof only cancels translations in a natural
remainder test, and works also for the trivial modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open GaussianRationalSyntheticDivision (qmul_congr)

variable {m j : PTm n}

private theorem cancel_offset (h : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (e : Γ ⊢[PRAAx] rem (k+j) m ≐ rem j m) :
    Γ ⊢[PRAAx] rem k m ≐ rem zero m := by
  have u := rem_add_congr h e (.eqRefl (rem (pred m*j) m))
  refine (rem_add_mul' (q := j) h).eqSymm.eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (u.eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_mul' (q := j) h))))
  all_goals ipra_rw [h,pred_succ]; ipra_ring

theorem translated_bit (k j : PTm n) (h : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] eqb (rem (k+j) m) (rem j m) ≐ eqb (rem k m) (rem zero m) := by
  ipra_rcases eq_or_ne (rem k m) (rem zero m) as e | e with [h]
  · have u := (rem_add_congr h e (.eqRefl (rem j m))).eqTrans
      (congrAp2 remF (zero_add j) (.eqRefl m))
    exact (eqb_of_eq u).eqTrans (eqb_of_eq e).eqSymm
  · exact (eqb_of_ne (.impI (e.wk.impE (cancel_offset h.wk Prf.hyp0)))).eqTrans (eqb_of_ne e).eqSymm

theorem translated_factor (e k j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] ramanujanFactor p e (k+j) j ≐ ramanujanFactor p e k zero := by
  have h := Common.pos_of_two_le hp
  unfold ramanujanFactor
  exact signed_congr_parts (congrMul (.eqRefl _) (translated_bit k j (Common.pos_pw h _)))
    (congrMul (.eqRefl _) (translated_bit k j (Common.pos_pw h _)))

theorem translated_product (q k j : PTm n) :
    Γ ⊢[PRAAx] traceProduct q (k+j) j ≐ traceProduct q k zero := by
  unfold traceProduct
  ipra_binduct_upto (factorCount q) using [subst_ramanujan,subst_factorCount]
  · exact (ramanujan_zero _ _ _ _ _).eqTrans (ramanujan_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,ht] using [subst_ramanujan,subst_factorCount]
    have hp := (prime_selected ht).andE₁
    exact (ramanujan_succ _ _ _ _ _ _ hp).eqTrans
      ((qmul_congr ih (translated_factor _ _ _ hp)).eqTrans (ramanujan_succ _ _ _ _ _ _ hp).eqSymm)

#print axioms translated_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
