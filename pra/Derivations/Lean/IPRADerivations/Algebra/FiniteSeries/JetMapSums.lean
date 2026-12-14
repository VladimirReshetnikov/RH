import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! Transport finite sums, actions, monomials and lower bounds on the
order of vanishing across a coefficient homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_sum (f g u : PTm 2) (Q D R S p I r s x N m y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 g (var 0) (Syn.shift y)) ≐
        inst2 u (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f N x (jetSum g Q D N m y) ≐ jetSum u p I N m z := by
  ipra_induct_upto m using [subst_jetMap,subst_jetSum]
  · refine (jet_map_congr f _ _ (jet_sum_zero g Q D N y)).eqTrans ?_
    exact (jet_map_zero _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (jet_sum_zero u p I N z).eqSymm
  · ipra_step [ih,hi] with [h] using [subst_coeffHom,subst_jetMap,subst_jetSum]
    refine (jet_map_congr f _ _ (jet_sum_succ g _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ u _ _ _ _ _).eqSymm)
    exact (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem jet_map_act (f : PTm 2) (Q D R S p I r s x N C A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetAct Q D R S N C A) ≐
      jetAct p I r s N (inst2 f C x) (jetMap f N x A) := by
  refine sequence_congr_bounded (jetMapBody f) jetActBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_coeffHom,subst_jetAct,subst_jetActData,subst_jetMap,subst_inst2]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  refine (congrInst2 f (jet_act_at _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_map_at f _ _ _ _ hi).eqSymm)

theorem jet_map_vanish (f : PTm 2) (Q D R S p I r s x N A a : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (hA : Γ ⊢[PRAAx] jetVanish Q D N A a) :
    Γ ⊢[PRAAx] jetVanish p I N (jetMap f N x A) a := by
  unfold jetVanish
  ipra_enter [hi,ha] with [h,hA] using [subst_coeffHom,subst_jetVanish,subst_jetMap]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  exact (congrInst2 f (jet_vanish_at _ _ _ _ _ _ hA hi ha) (.eqRefl _)).eqTrans h.andE₁

theorem jet_map_monomial (f : PTm 2) (Q D R S p I r s x N e V : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetMonomial Q D N e V) ≐ jetMonomial p I N e (inst2 f V x) := by
  refine sequence_congr_bounded (jetMapBody f) monomialBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_coeffHom,subst_jetMonomial,subst_monomialData,subst_inst2]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (monomial_body _ _ _ _ _).eqSymm)
  ipra_scope i sh Δ shifting [e]
  ipra_cases (eq_or_ne e' i) as [same,diff] with [h,hi]
  · exact (congrInst2 f (jet_monomial_hit _ _ _ _ _ _ hi same) (.eqRefl _)).eqTrans
      (select_one _ _ _ (eqb_of_eq same)).eqSymm
  · exact (congrInst2 f (jet_monomial_miss _ _ _ _ _ _ hi diff) (.eqRefl _)).eqTrans
      (h.andE₁.eqTrans (select_zero _ _ _ (eqb_of_ne diff)).eqSymm)

theorem jet_map_indeterminate (f : PTm 2) (Q D R S p I r s x N : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (indeterminateJet Q D R S N) ≐ indeterminateJet p I r s N :=
  (jet_map_monomial f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) h.andE₂.andE₁)

theorem jet_map_lacunary (f : PTm 2) (Q D R S p I r s x N A b k T j : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (lacunary Q D R S N A b k T j) ≐
      lacunary p I r s N (jetMap f N x A) b k T j := by
  unfold lacunary
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [_hi] with [h] using [subst_coeffHom,subst_jetMap,subst_lacunaryData]
  refine (jet_map_congr f _ _ (lacunary_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (lacunary_at _ _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms jet_map_sum
#print axioms jet_map_act
#print axioms jet_map_vanish
#print axioms jet_map_monomial
#print axioms jet_map_indeterminate
#print axioms jet_map_lacunary

end LeanProofs.IPRA.Algebra.FiniteSeries
