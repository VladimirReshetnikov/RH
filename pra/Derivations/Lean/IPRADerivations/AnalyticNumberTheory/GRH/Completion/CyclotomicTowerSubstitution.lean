import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionZeros

/-! Horner evaluation commutes with the substitution X ↦ X^r.
Both coefficients and the argument may be arbitrary Gaussian codes.
The theorem also applies to the empty coefficient list. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qmul horner hornerF horner_zero horner_succ)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixLaw (F r z k : PTm n) : Fm PTm n :=
  horner (compose F r) z (succ (k*r)) ≐ horner F (power z r) (succ k)

ipra_subst prefixLaw

private theorem initial_product (F z : PTm n) :
    Γ ⊢[PRAAx] qmul (horner F z zero) z ≐ GaussianRationalHorner.qzero :=
  (qmul_congr (horner_zero F z) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem prefix_base (F r z m : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] prefixLaw F r z zero := by
  refine (congrAp3 hornerF (congrSucc (zero_mul r)) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (horner_succ _ _ _).eqTrans (Prf.eqTrans ?_ (horner_succ _ _ _).eqSymm)
  exact qadd_congr ((initial_product _ _).eqTrans (initial_product _ _).eqSymm)
    (compose_leading F r m hF hr)

theorem prefix_step (F r z m k : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] lt k m)
    (ih : Γ ⊢[PRAAx] prefixLaw F r z k) :
    Γ ⊢[PRAAx] prefixLaw F r z (succ k) := by
  refine (horner_succ _ _ _).eqTrans (Prf.eqTrans ?_ (horner_succ _ _ _).eqSymm)
  exact qadd_congr ((gap_product F r z m k hF hr hk).eqTrans (qmul_congr ih (.eqRefl _)))
    (compose_multiple F r m (succ k) hF hr hk)

theorem compose_prefix (F r z m k : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] horner (compose F r) z (succ (k*r)) ≐ horner F (power z r) (succ k) := by
  change Γ ⊢[PRAAx] prefixLaw F r z k
  ipra_qfind_upto k with
    (prefixLaw (Syn.shift F) (Syn.shift r) (Syn.shift z) (var 0)) [subst_prefixLaw]
  · exact prefix_base _ _ _ _ hF hr
  · ipra_step [ih,hj] with [hF,hr,hk] using [subst_length]
    exact prefix_step _ _ _ _ _ hF hr (lt_of_lt_of_le hj hk) ih

theorem compose_value (F r z : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] evaluate (compose F r) z ≐ evaluate F (power z r) := by
  unfold evaluate
  refine Prf.orE (lt_or_le zero (length F)) ?_ ?_
  · have hF := Common.pos_of_one_le (show lt zero (length F) :: Γ ⊢[PRAAx] le one (length F) from Prf.hyp0)
    exact (congrAp3 hornerF (compose_length F r _ hF) (.eqRefl _) (.eqRefl _)).eqTrans
      ((compose_prefix F r z _ _ hF hr.wk (le_refl _)).eqTrans
        (congrAp3 hornerF hF.eqSymm (.eqRefl _) (.eqRefl _)))
  · have hF : le (length F) zero :: Γ ⊢[PRAAx] length F ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    exact (congrAp3 hornerF (compose_empty F r hF) (.eqRefl _) (.eqRefl _)).eqTrans
      ((horner_zero _ _).eqTrans ((congrAp3 hornerF hF (.eqRefl _) (.eqRefl _)).eqTrans
        (horner_zero _ _)).eqSymm)

#print axioms prefix_base
#print axioms prefix_step
#print axioms compose_prefix
#print axioms compose_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
