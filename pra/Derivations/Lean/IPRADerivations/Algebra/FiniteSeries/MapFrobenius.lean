import IPRADerivations.Algebra.FiniteSeries.FrobeniusMonomial
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # Map a linear Frobenius series at the same prime

The coefficient map changes the scalar in the starting monomial.
The exponents and the truncation length are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_linear_frobenius (f : PTm 2) (p F R S J r s x d X e : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f p F R S p J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (linearFrobeniusSeries p F R S d X e) ≐
      linearFrobeniusSeries p J r s d (inst2 f X x) e := by
  unfold linearFrobeniusSeries
  refine (jet_map_lacunary f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  ipra_rw [jet_map_monomial f _ _ _ _ _ _ _ _ _ _ _ _ hom] using [subst_lacunary]

#print axioms map_linear_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
