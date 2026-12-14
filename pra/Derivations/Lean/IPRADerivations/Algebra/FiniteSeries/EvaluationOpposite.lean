import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationHalf
import IPRADerivations.Algebra.FiniteSeries.OppositeUnits

/-! # Normalizing an evaluation and taking its opposite twice -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_scale_one (q F R S d N Y C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let A := evalJet q F R S d N Y C
    Γ ⊢[PRAAx] jetScale q F N one A ≐ A := by
  dsimp only
  unfold evalJet taylorAt
  refine jet_sum_scale _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_taylorData]
  ipra_scope i sh Δ shifting [q,F,R,S,N,Y,C]
  have term := taylor_body_at (Γ := Δ) jetEntry q' F' R' S' N' Y' C' i
  exact (jet_scale_congr _ _ _ (.eqRefl _) term).eqTrans
    ((scale_one_action _ _ _ _ _ _ _ hq).eqTrans term.eqSymm)

variable [ModularCoefficients]

theorem jet_opposite_twice (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (norm : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetScale q F N (pred q) (jetScale q F N (pred q) A) ≐ A := by
  have self := norm.eqSymm
  refine Prf.eqTrans ?_ norm
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,self] using [subst_jetScale,subst_entry]
  ipra_scope i sh Δ shifting [q,F,N,A]
  have oneA := (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr self.eqSymm (.eqRefl i))
  have neg : Δ ⊢[PRAAx] coeffScale q' F' one (coeffScale q' F' (pred q') (entry A' i)) ≐
      coeffScale q' F' (pred q') (entry A' i) := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (coeff_opposite_of_sum _ _ _ _ hq oneA neg (coeff_add_inverse _ _ _ hq oneA)).eqSymm.eqTrans
    (entry_congr self (.eqRefl _))

theorem eval_jet_opposite_twice (q F R S d N Y C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let opp := jetScale q F (succ d) (pred q)
    Γ ⊢[PRAAx] evalJet q F R S d N Y (opp (opp C)) ≐ evalJet q F R S d N Y C := by
  refine (eval_jet_scale _ _ _ _ _ _ _ _ _ hq).eqTrans ?_
  refine (jet_scale_congr _ _ _ (.eqRefl _) (eval_jet_scale _ _ _ _ _ _ _ _ _ hq)).eqTrans ?_
  exact jet_opposite_twice _ _ _ _ hq (eval_jet_scale_one _ _ _ _ _ _ _ _ hq)

#print axioms eval_jet_scale_one
#print axioms jet_opposite_twice
#print axioms eval_jet_opposite_twice

end LeanProofs.IPRA.Algebra.FiniteSeries
