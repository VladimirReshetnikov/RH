import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # Normalize a monomial after applying a coefficient homomorphism

The inverse J belongs to a chosen lift B. The actual coefficient b
need only have the same image as B, and only when its degree occurs
in the output. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_leading_unit (f : PTm 2) (Q D R S p I r s x N m J B b : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (inv : Γ ⊢[PRAAx] coeffMul Q D R S J B ≐ coeffUnit Q D R S)
    (row : Γ ⊢[PRAAx] lt m N ⟶ inst2 f b x ≐ inst2 f B x) :
    Γ ⊢[PRAAx] jetMap f N x (jetMonomial Q D N m (coeffMul Q D R S J b)) ≐
      jetMonomial p I N m (coeffUnit p I r s) := by
  refine (jet_map_monomial _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  ipra_cases (lt_or_le m N) as [live,out] with [hom,inv,row]
  · refine jet_monomial_congr _ _ _ (.eqRefl _) ?_
    refine (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) (row.impE live)).eqTrans ?_
    refine (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm.eqTrans ?_
    exact (congrInst2 f inv (.eqRefl _)).eqTrans hom.andE₂.andE₁
  · exact (jet_monomial_out _ _ _ _ _ out).eqTrans (jet_monomial_out _ _ _ _ _ out).eqSymm

#print axioms jet_map_leading_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
