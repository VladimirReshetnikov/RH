import IPRADerivations.Algebra.FiniteSeries.EvaluationDegree
import IPRADerivations.Algebra.FiniteSeries.HalfPrefix
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct
import IPRADerivations.Algebra.FiniteSeries.LinearOrder
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization

/-! # Evaluate a square with the initial degrees halved

For a homogeneous linear input the first three coefficient slots
become the entire range of addresses below the cubic block. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_one_action (q F R S N C A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetAct q F R S N C A) ≐ jetAct q F R S N C A := by
  have eq := jet_const_mul q F R S N C A hq
  exact (jet_scale_congr _ _ _ (.eqRefl _) eq.eqSymm).eqTrans
    ((jet_scale_one_product _ _ _ _ _ _ _ hq).eqTrans eq)

variable [ModularCoefficients]

theorem eval_half_square (p F R S d L Z C Y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous p F d L one Z) :
    let a := wordBlock d L
    let N := wordLength d L
    let W := jetAct p F R S (succ d) C (jetMul p F R S (succ d) Y Y)
    let ev := evalJet p F R S d N Z
    let E := ev (halfPrefix p F (succ d) W (succ two))
    Γ ⊢[PRAAx] doubleBelow p F N E (jetAct p F R S N C (jetMul p F R S N (ev Y) (ev Y))) (a+a+a) ⋏
      (jetAdd p F N (jetZero p F N) E ≐ E) := by
  intro a N W ev E
  have pos := le_trans Common.one_le_two hp
  have low := word_linear_vanish _ _ _ _ _ hom
  have below := half_prefix_double p F (succ d) W (succ two) pos odd (scale_one_action _ _ _ _ _ _ _ pos)
  have norm := half_prefix_normalized p F (succ d) W (succ two) pos
  refine .andI ?_ ?_
  · have step := eval_jet_double_below p F R S _ _ _ _ _ _ pos supp hom below
    have act : Γ ⊢[PRAAx] ev W ≐ jetAct p F R S N C (jetMul p F R S N (ev Y) (ev Y)) :=
      (eval_jet_act _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans
        (jet_act_congr _ _ _ _ _ (.eqRefl _) (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hp hF hR low (le_refl _)))
    have cut : Γ ⊢[PRAAx] wordBlock d L * succ two ≐ a+a+a := by
      unfold a
      ipra_ring
    unfold ev at act
    ipra_rw [act,cut] at step using [subst_doubleBelow]
    exact step
  refine (jet_add_congr _ _ _ (eval_jet_zero p F R S d N Z pos).eqSymm (.eqRefl _)).eqTrans ?_
  exact (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) norm)

#print axioms scale_one_action
#print axioms eval_half_square

end LeanProofs.IPRA.Algebra.FiniteSeries
