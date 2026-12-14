import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.Support

/-! # Transport support and normalization along a coefficient map

The support test and the truncation order stay fixed. The target
series inherits both the unit action and the initial coefficient
from the source. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_support (f m : PTm 2) (Q D R S p I r s x u N A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (hA : Γ ⊢[PRAAx] jetSupport m u Q D N A) :
    Γ ⊢[PRAAx] jetSupport m u p I N (jetMap f N x A) := by
  unfold jetSupport
  ipra_enter [hi,out] with [h,hA] using [subst_coeffHom,subst_jetSupport,subst_jetMap,subst_inst2]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  exact (congrInst2 f (jet_support_at m _ _ _ _ _ _ hA hi out) (.eqRefl _)).eqTrans h.andE₁

theorem jet_map_fixed (f : PTm 2) (Q D R S p I r s x N A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (fixed : Γ ⊢[PRAAx] jetMul Q D R S N A (jetUnit Q D R S N) ≐ A) :
    Γ ⊢[PRAAx] jetMul p I r s N (jetMap f N x A) (jetUnit p I r s N) ≐ jetMap f N x A := by
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_map_unit f _ _ _ _ _ _ _ _ _ _ h).eqSymm).eqTrans ?_
  exact (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ h).eqSymm.eqTrans (jet_map_congr f _ _ fixed)

theorem jet_map_initial (f : PTm 2) (Q D R S p I r s x N A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (hN : Γ ⊢[PRAAx] le one N)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit Q D R S) :
    Γ ⊢[PRAAx] entry (jetMap f N x A) zero ≐ coeffUnit p I r s :=
  (jet_map_at f N x A zero hN).eqTrans ((congrInst2 f init (.eqRefl x)).eqTrans h.andE₂.andE₁)

#print axioms jet_map_support
#print axioms jet_map_fixed
#print axioms jet_map_initial

end LeanProofs.IPRA.Algebra.FiniteSeries
