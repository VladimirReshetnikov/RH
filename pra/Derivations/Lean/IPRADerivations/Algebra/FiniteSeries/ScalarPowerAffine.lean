import IPRADerivations.Algebra.FiniteSeries.ScalarPowerCalculus

/-! # Affine combinations of scalar power sums

The pointwise hypothesis is equality after taking residues. Scaling
uses a natural representative and therefore covers negative weights. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledScalar (g : PTm 2) : PTm 2 :=
  fstT (var 1) * inst2 g (var 0) (sndT (var 1))

private theorem scaled_scalar_at (g : PTm 2) (a y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledScalar g) i (pairT a y) ≐ a * inst2 g i y := by
  ipra_eval! [scaledScalar,subst_inst2,subst_pairT]

variable [Coefficients] [ModularCoefficients]
  {q m a x y z : PTm n} {f g h : PTm 2}

theorem scalar_power_affine (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 h (var 0) (Syn.shift z)) (Syn.shift q) ≐
      rem (inst2 f (var 0) (Syn.shift x) + Syn.shift a * inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] scalarPowerSum h q F R S W m z ≐
      coeffAdd q F (scalarPowerSum f q F R S W m x)
        (coeffScale q F a (scalarPowerSum g q F R S W m y)) := by
  have scale : Γ ⊢[PRAAx] coeffScale q F a (scalarPowerSum g q F R S W m y) ≐
      scalarPowerSum (scaledScalar g) q F R S W m (pairT a y) := by
    refine scalar_power_scale _ _ _ _ hq ?_
    ipra_enter [_hi] using [subst_pairT]
    exact (scaled_scalar_at _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (sum_congr _ _ (.eqRefl _) scale.eqSymm)
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_productData,subst_pairT]
  refine (scalar_power_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (scale_rem_congr _ _ hq (rows.allOpen.wk.impE hi)).eqTrans ?_
  refine (scalar_add_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (scalar_power_body_at _ _ _ _ _ _ _ _).eqSymm ?_)
  exact (scale_scalar_congr _ _ _ (scaled_scalar_at _ _ _ _).eqSymm).eqTrans
    (scalar_power_body_at _ _ _ _ _ _ _ _).eqSymm

#print axioms scalar_power_affine

end LeanProofs.IPRA.Algebra.FiniteSeries
