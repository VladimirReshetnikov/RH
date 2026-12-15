import IPRADerivations.Algebra.FiniteSeries.ClearedExponential
import IPRADerivations.Algebra.FiniteSeries.ScaledActionMap

/-! # Change the coefficient algebra in the cleared exponential

The weights depend on p, the precision and the two degrees.
A homomorphism at this modulus can move the entire exponent
and the distinguished parameter together. No choice of basis
or invertibility of a factorial is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients]

def jetExponential (p k F R S X d N A m : PTm n) :=
  jetSum jetMainBody (pw p k) F N (succ m) (jetMainData p k F R S X d N A)
omit [Coefficients] in
ipra_subst jetExponential [subst_jetSum,subst_jetMainData]

variable [ModularCoefficients]

theorem jet_map_exponential (φ : PTm 2) (p k D R S J r s x X d N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    Γ ⊢[PRAAx] jetMap φ N x (jetExponential p k D R S X d N A m) ≐
      jetExponential p k J r s (inst2 φ X x) d N (jetMap φ N x A) m := by
  refine jet_map_sum φ jetMainBody jetMainBody _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [_hi] with [hq,hom] using
    [subst_jetMainData,subst_inst2,subst_jetMap,subst_coeffHom,pw]
  ipra_rw [jet_main_at,jet_main_at] using [subst_jetMap]
  exact jet_map_scaled_act_power φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hq hom

#print axioms jet_map_exponential

end LeanProofs.IPRA.Algebra.FiniteSeries
