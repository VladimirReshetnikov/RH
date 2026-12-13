import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionData

/-! Between two successive source coefficients a Horner scan reads r−1
zeros. Accounting for the multiplication at the next source coefficient
makes the multiplier exactly z^r, including for a raw argument z. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qmul_canonical horner hornerF horner_succ horner_canonical)
open GaussianRationalReciprocal (power powerF power_zero power_succ)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right qmul_associative)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gapLaw (F r z k j : PTm n) : Fm PTm n :=
  horner (compose F r) z (succ (k*r+j)) ≐
    qmul (horner (compose F r) z (succ (k*r))) (power z j)

ipra_subst gapLaw

theorem gap_base (F r z k : PTm n) : Γ ⊢[PRAAx] gapLaw F r z k zero :=
  (congrAp3 hornerF (congrSucc (add_zero _)) (.eqRefl _) (.eqRefl _)).eqTrans
    ((qmul_congr (.eqRefl _) (power_zero _)).eqTrans
      (qmul_one_right _ (horner_canonical _ _ _))).eqSymm

theorem gap_step (F r z m k j : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt (succ j) r)
    (ih : Γ ⊢[PRAAx] gapLaw F r z k j) :
    Γ ⊢[PRAAx] gapLaw F r z k (succ j) := by
  have a := (congrAp3 hornerF (add_succ (k*r) j) (.eqRefl (compose F r)) (.eqRefl z)).eqTrans ih
  refine (horner_succ _ _ _).eqTrans ((qadd_congr (qmul_congr a (.eqRefl _))
    (compose_gap F r m k j hF hk hj)).eqTrans ?_)
  exact (qadd_zero_right _ (qmul_canonical _ _)).eqTrans
    ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (power_succ _ _).eqSymm))

theorem gap_scan (F r z m k : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] gapLaw F r z k (pred r) := by
  have h := Common.pred_lt (Common.pos_of_one_le hr)
  ipra_qfind_upto (pred r) with
    (gapLaw (Syn.shift F) (Syn.shift r) (Syn.shift z) (Syn.shift k) (var 0)) [subst_gapLaw]
  · exact gap_base _ _ _ _
  · ipra_step [ih,hj] with [hF,hk,h] using [subst_length]
    exact gap_step _ _ _ _ _ _ hF hk (lt_of_le_of_lt hj h) ih

theorem gap_product (F r z m k : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] qmul (horner (compose F r) z (succ k*r)) z ≐
      qmul (horner (compose F r) z (succ (k*r))) (power z r) := by
  have d := Common.pos_of_one_le hr
  have a : Γ ⊢[PRAAx] succ k*r ≐ succ (k*r+pred r) :=
    (succ_mul k r).eqTrans ((congrAdd (.eqRefl _) d).eqTrans (add_succ _ _))
  have b := (congrAp3 hornerF a (.eqRefl _) (.eqRefl _)).eqTrans (gap_scan F r z m k hF hr hk)
  refine (qmul_congr b (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans ?_)
  exact qmul_congr (.eqRefl _) ((congrAp2 powerF d (.eqRefl z)).eqTrans (power_succ _ _)).eqSymm

#print axioms gap_base
#print axioms gap_step
#print axioms gap_scan
#print axioms gap_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
