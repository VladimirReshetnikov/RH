import IPRADerivations.Algebra.FiniteSeries.DegreeClass
import IPRADerivations.Algebra.FiniteSeries.DegreeActions
import IPRADerivations.Algebra.FiniteSeries.DilationConstants
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Linearity of degree projections

The same argument applies to any weight that depends on the degree.
No support or normalization is required for these identities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_weights_add (w : PTm 2) (q F d L x A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    Γ ⊢[PRAAx] degreeWeights w q F d L (jetAdd q F N A B) x ≐
      jetAdd q F N (degreeWeights w q F d L A x) (degreeWeights w q F d L B x) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_degreeWeights,subst_wordLength,subst_jetAdd]
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (degree_weight_at _ _ _ _ _ _ _ _ hi).eqSymm (degree_weight_at _ _ _ _ _ _ _ _ hi).eqSymm)

theorem degree_weights_sum (w f g : PTm 2) (q F d L z t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      degreeWeights w (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift z) ≐ inst2 g (var 0) (Syn.shift y))) :
    let N := wordLength d L
    Γ ⊢[PRAAx] degreeWeights w q F d L (jetSum f q F N t x) z ≐ jetSum g q F N t y := by
  dsimp only
  ipra_induct_upto t using [subst_degreeWeights,subst_wordLength,subst_jetSum]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g] using [subst_degreeWeights]
    exact degree_weights_zero _ _ _ _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_degreeWeights,subst_wordLength,subst_jetSum]
    ipra_rw [jet_sum_succ f,jet_sum_succ g] using [subst_degreeWeights]
    exact (degree_weights_add _ _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem degree_class_congr (q F d L m a : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] degreeClass q F d L m a A ≐ degreeClass q F d L m a B := by
  ipra_rw [h] using [subst_degreeClass]

theorem degree_class_zero (q F d L m a : PTm n) :
    let Z := jetZero q F (wordLength d L)
    Γ ⊢[PRAAx] degreeClass q F d L m a Z ≐ Z :=
  degree_weights_zero _ _ _ _ _ _

theorem degree_class_add (q F d L m a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    let P := degreeClass q F d L m a
    Γ ⊢[PRAAx] P (jetAdd q F N A B) ≐ jetAdd q F N (P A) (P B) :=
  degree_weights_add _ _ _ _ _ _ _ _ hq

theorem degree_class_scale (q F d L m a c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    let P := degreeClass q F d L m a
    Γ ⊢[PRAAx] P (jetScale q F N c A) ≐ jetScale q F N c (P A) :=
  degree_weights_scale _ _ _ _ _ _ _ _ hq

theorem degree_class_act (q F R S d L m a X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let N := wordLength d L
    let P := degreeClass q F d L m a
    Γ ⊢[PRAAx] P (jetAct q F R S N X A) ≐ jetAct q F R S N X (P A) :=
  degree_weights_act _ _ _ _ _ _ _ _ _ _ hq hF

theorem degree_class_sum (f g : PTm 2) (q F d L m a t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      degreeClass (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
        (Syn.shift m) (Syn.shift a) (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    let N := wordLength d L
    Γ ⊢[PRAAx] degreeClass q F d L m a (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  refine degree_weights_sum degreeClassWeight _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi]
  exact rows.allOpen.wk.impE hi

#print axioms degree_weights_add
#print axioms degree_weights_sum
#print axioms degree_class_congr
#print axioms degree_class_zero
#print axioms degree_class_add
#print axioms degree_class_scale
#print axioms degree_class_act
#print axioms degree_class_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
