import IPRADerivations.Algebra.FiniteSeries.JetWeights
import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.Algebra.FiniteSeries.CartesianSums

/-! # Euler differentiation of ordinary univariate jets

The coefficient of degree i is multiplied by i. This preserves the
precision of the jet and commutes with constant actions. The second
sum rule keeps a common factor outside the differentiated sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetEuler (q F N A : PTm n) := jetWeights (var 0) q F N zero A
omit [Coefficients] in
ipra_subst jetEuler [subst_jetWeights]

theorem jet_euler_at (q F N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetEuler q F N A) i ≐ coeffScale q F i (entry A i) :=
  jet_weights_at (var 0) _ _ _ _ _ _ hi

theorem jet_euler_congr (q F N : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetEuler q F N A ≐ jetEuler q F N B :=
  jet_weights_congr _ _ _ _ _ h

theorem jet_euler_zero (q F N : PTm n) :
    Γ ⊢[PRAAx] jetEuler q F N (jetZero q F N) ≐ jetZero q F N :=
  jet_weights_zero _ _ _ _ _

theorem jet_euler_add (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let E := jetEuler q F N
    Γ ⊢[PRAAx] E (jetAdd q F N A B) ≐ jetAdd q F N (E A) (E B) :=
  jet_weights_add _ _ _ _ _ _ _ hq

theorem jet_euler_scale (q F N a A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetEuler q F N (jetScale q F N a A) ≐ jetScale q F N a (jetEuler q F N A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetEuler,subst_jetScale]
  refine (jet_euler_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_euler_at _ _ _ _ _ hi)).eqSymm
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm] using [subst_coeffScale]

theorem jet_euler_act (q F R S N a A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetEuler q F N (jetAct q F R S N a A) ≐ jetAct q F R S N a (jetEuler q F N A) :=
  jet_weights_act _ _ _ _ _ _ _ _ _ hq hF

theorem jet_euler_rescale (q F R S N a A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetEuler q F N (jetRescale q F R S N a A) ≐
      jetRescale q F R S N a (jetEuler q F N A) :=
  jet_weights_rescale _ _ _ _ _ _ _ _ _ hq hF

theorem jet_euler_sum (f g : PTm 2) (q F N t x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetEuler (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetEuler q F N (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_jetEuler,subst_jetSum]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g] using [subst_jetEuler]
    exact jet_euler_zero _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_jetEuler,subst_jetSum]
    ipra_rw [jet_sum_succ f,jet_sum_succ g,jet_euler_add _ _ _ _ _ hq] using [subst_jetEuler]
    exact jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)

theorem jet_euler_sum_mul (f g : PTm 2) (q F R S N B t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetEuler (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) ≐
        jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (inst2 g (var 0) (Syn.shift y)) (Syn.shift B))) :
    Γ ⊢[PRAAx] jetEuler q F N (jetSum f q F N t x) ≐ jetMul q F R S N (jetSum g q F N t y) B := by
  ipra_induct_upto t using [subst_jetEuler,subst_jetMul,subst_jetSum]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g,jet_zero_mul] using [subst_jetEuler,subst_jetMul]
    exact jet_euler_zero _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_jetEuler,subst_jetMul,subst_jetSum]
    ipra_rw [jet_sum_succ f,jet_sum_succ g,jet_euler_add _ _ _ _ _ hq,jet_add_mul _ _ _ _ _ _ _ _ hq]
      using [subst_jetEuler,subst_jetMul]
    exact jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)

variable [ModularCoefficients]

theorem jet_euler_const (q F N a : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetEuler q F N (jetConst q F N a) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetEuler,subst_jetConst,subst_jetZero]
  refine (jet_euler_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  unfold jetConst
  refine (scalar_right_congr _ _ _ (sequence_decode constantBody hi)).eqTrans ?_
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [hq]
  · ipra_rw [z] using [subst_coeffScale,subst_inst2]
    exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _)
  · ipra_rw [s,constant_succ] using [subst_coeffScale,subst_inst2]
    exact scalar_zero_vec _ _ _

theorem jet_euler_unit (q F R S N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetEuler q F N (jetUnit q F R S N) ≐ jetZero q F N :=
  jet_euler_const _ _ _ _ hq

#print axioms jet_euler_at
#print axioms jet_euler_congr
#print axioms jet_euler_zero
#print axioms jet_euler_add
#print axioms jet_euler_scale
#print axioms jet_euler_act
#print axioms jet_euler_rescale
#print axioms jet_euler_sum
#print axioms jet_euler_sum_mul
#print axioms jet_euler_const
#print axioms jet_euler_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
