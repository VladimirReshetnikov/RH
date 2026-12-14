import IPRADerivations.Algebra.FiniteSeries.LinearRetraction
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Descending a substitution in an extended coefficient algebra

The projection j is additive and linear over the base. Each power
of the argument is the image of a base power, so the projection
only needs to act on the outer coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_linear_eval (f j : PTm 2) (q F R S J r s x y d N Y C : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] jetMap j N y (evalJet q J r s d N (jetMap f N x Y) C) ≐
      evalJet q F R S d N Y (jetMap j (succ d) y C) := by
  refine jet_linear_sum f j (taylorBody jetEntry) (taylorBody jetEntry)
    q F R S J r s x y N (succ d) _ _ lin ?_
  ipra_enter [hi] with [hom,lin] using [subst_coeffHom,subst_coeffLinear,subst_jetMap,subst_taylorData]
  refine (jet_map_congr j _ _ (taylor_body_at jetEntry _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_map_congr j _ _ (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm)).eqTrans ?_
  refine (jet_linear_act f j _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans ?_
  refine Prf.eqTrans ?_ (taylor_body_at jetEntry _ _ _ _ _ _ _ _).eqSymm
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (congrInst2 j (jet_entry _ _) (.eqRefl _)).eqTrans
    ((jet_entry _ _).eqTrans (jet_map_at j _ _ _ _ hi)).eqSymm

theorem descend_evaluation (f j : PTm 2) (q F R S J r s x y d N Y T C : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q F x y)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y)
    (norm : Γ ⊢[PRAAx] jetScale q F N one T ≐ T)
    (eq : Γ ⊢[PRAAx] jetMap f N x T ≐ evalJet q J r s d N (jetMap f N x Y) C) :
    Γ ⊢[PRAAx] T ≐ evalJet q F R S d N Y (jetMap j (succ d) y C) :=
  (jet_map_retraction f j _ _ _ _ _ _ ret norm).eqSymm.eqTrans
    ((jet_map_congr j _ _ eq).eqTrans (jet_linear_eval f j _ _ _ _ _ _ _ _ _ _ _ _ _ hom lin))

#print axioms jet_linear_eval
#print axioms descend_evaluation

end LeanProofs.IPRA.Algebra.FiniteSeries
