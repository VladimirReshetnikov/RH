import IPRADerivations.Core.SumTactics

/-! # A single weighted entry and a linear combination of weights

Read an entry at a specified index and distribute two scaled weights
over the same finite family. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.WeightedFubini

open_ipra

variable {Γ : List (Fm PTm 1)}

theorem weighted_delta (w : PTm 2) (a : PTm 1) {p N : PTm 1} (hp : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ap2 (sumF ((eqb (var 0) (Syn.shift p)*Syn.shift a)*w)) N (var 0) ≐
      a * inst2 w p (var 0) := by
  refine Prf.eqTrans ?_ (congrMul (.eqRefl a) (sum_delta w (x := var 0) hp))
  refine sum_scale_bounded _ _ _ _ _ _ (.allImpI ?_)
  rw [shift_pairT,inst2_dB]
  refine Prf.eqTrans ?_ (congrMul (.eqRefl _)
    (congrMul ((Common.congrEqb (fst_pair _ _) (.eqRefl _)).eqTrans (eqb_comm _ _)).eqSymm
      (congrInst2 w (.eqRefl _) (snd_pair _ _)).eqSymm))
  rw [inst2_shift_var,inst2_shift_var]
  ipra_ring

theorem split_weights (f w w' : PTm 2) (u v N : PTm 1) :
    Γ ⊢[PRAAx] ap2 (sumF (f*(Syn.shift u*w + Syn.shift v*w'))) N (var 0) ≐
      u * ap2 (sumF (f*w)) N (var 0) + v * ap2 (sumF (f*w')) N (var 0) := by
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars]
  ipra_ring

#print axioms weighted_delta
#print axioms split_weights

end LeanProofs.IPRA.WeightedFubini
