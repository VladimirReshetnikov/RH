import IPRADerivations.Algebra.FiniteSeries.AdditiveReduction

/-! # Detect a projected series through a larger coefficient space

The first map extends the coefficients. The second observes
the larger space. The last map projects both observations. Only
their composite on the image of the first map matters. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reductionComposite (f g u : PTm 2) (x y z : PTm n) :=
  Fm.all (inst2 u (inst2 g (inst2 f (var 0) (Syn.shift x)) (Syn.shift y)) (Syn.shift z) ≐
    inst2 u (var 0) (Syn.shift z))

ipra_subst reductionComposite [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem reduction_composite_at (f g u : PTm 2) (x y z a : PTm n)
    (h : Γ ⊢[PRAAx] reductionComposite f g u x y z) :
    Γ ⊢[PRAAx] inst2 u (inst2 g (inst2 f a x) y) z ≐ inst2 u a z := by
  ipra_elim h at a using [reductionComposite,subst_inst2]

theorem jet_map_composite (f g u : PTm 2) (x y z N A : PTm n)
    (h : Γ ⊢[PRAAx] reductionComposite f g u x y z) :
    Γ ⊢[PRAAx] jetMap u N z (jetMap g N y (jetMap f N x A)) ≐ jetMap u N z A := by
  refine sequence_congr_bounded (jetMapBody u) (jetMapBody u) _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_jetMap,subst_reductionComposite]
  refine (jet_map_body u _ _ _).eqTrans (Prf.eqTrans ?_ (jet_map_body u _ _ _).eqSymm)
  refine (congrInst2 u ((jet_map_at g _ _ _ _ hi).eqTrans
    (congrInst2 g (jet_map_at f _ _ _ _ hi) (.eqRefl _))) (.eqRefl _)).eqTrans ?_
  exact reduction_composite_at f g u _ _ _ _ h

variable [Coefficients]

theorem weighted_sum_descent (f g u a b : PTm 2) (Q J p I x y z N A H W v w : PTm n)
    (comp : Γ ⊢[PRAAx] reductionComposite f g u x y z)
    (add : Γ ⊢[PRAAx] additiveReduction g Q J p I y)
    (scal : Γ ⊢[PRAAx] scaleFamily g Q J p I y)
    (sum : Γ ⊢[PRAAx] jetMap f N x A ≐ weightedSum a Q J N H W v)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      jetMap g (Syn.shift N) (Syn.shift y) (inst2 a (var 0) (Syn.shift v)) ≐
        inst2 b (var 0) (Syn.shift w))) :
    Γ ⊢[PRAAx] jetMap u N z A ≐ jetMap u N z (weightedSum b p I N H W w) :=
  (jet_map_composite f g u x y z N A comp).eqSymm.eqTrans
    (jet_map_congr u N z ((jet_map_congr g N y sum).eqTrans
      (additive_map_weighted g a b Q J p I y N H W v w add scal rows)))

#print axioms reduction_composite_at
#print axioms jet_map_composite
#print axioms weighted_sum_descent

end LeanProofs.IPRA.Algebra.FiniteSeries
