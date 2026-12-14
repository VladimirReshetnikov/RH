import IPRADerivations.Algebra.FiniteSeries.AdditiveReduction
import IPRADerivations.Algebra.FiniteSeries.WeightedSupport

/-! # Preserve support and vanishing under additive maps

For a linear return after multiplication, preservation of zero
suffices for both support tests. Additivity also transports
normalization by addition of zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem additive_map_support (f m : PTm 2) (Q D p I x u N A : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x)
    (hA : Γ ⊢[PRAAx] jetSupport m u Q D N A) :
    Γ ⊢[PRAAx] jetSupport m u p I N (jetMap f N x A) := by
  unfold jetSupport
  ipra_enter [hi,out] with [h,hA] using [subst_additiveReduction,subst_jetSupport,subst_jetMap,subst_inst2]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  exact (congrInst2 f (jet_support_at m _ _ _ _ _ _ hA hi out) (.eqRefl _)).eqTrans h.andE₁

theorem additive_map_vanish (f : PTm 2) (Q D p I x N A a : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x)
    (hA : Γ ⊢[PRAAx] jetVanish Q D N A a) :
    Γ ⊢[PRAAx] jetVanish p I N (jetMap f N x A) a := by
  unfold jetVanish
  ipra_enter [hi,ha] with [h,hA] using [subst_additiveReduction,subst_jetVanish,subst_jetMap]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  exact (congrInst2 f (jet_vanish_at _ _ _ _ _ _ hA hi ha) (.eqRefl _)).eqTrans h.andE₁

theorem additive_map_normalized (f : PTm 2) (Q D p I x N A : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x)
    (norm : Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ A) :
    Γ ⊢[PRAAx] jetAdd p I N (jetZero p I N) (jetMap f N x A) ≐ jetMap f N x A := by
  refine (jet_add_congr _ _ _ (additive_map_zero f _ _ _ _ _ _ h).eqSymm (.eqRefl _)).eqTrans ?_
  exact (additive_map_add f _ _ _ _ _ _ _ _ h).eqSymm.eqTrans (jet_map_congr f _ _ norm)

#print axioms additive_map_support
#print axioms additive_map_vanish
#print axioms additive_map_normalized

end LeanProofs.IPRA.Algebra.FiniteSeries
