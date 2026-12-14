import IPRADerivations.Algebra.FiniteSeries.MonomialScale
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.BinomialMap

/-! # Transport scaled monomial powers along a coefficient homomorphism

The power absorbs a unit even for an unreduced base. This lets us map
the scaled product using just the additive and multiplicative laws of
the homomorphism, without requiring it to commute with all scalings. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_map_scaled_power (f : PTm 2) (Q D R S q J r s x a V j : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q D a (coeffPower Q D R S V j)) x ≐
      coeffScale q J a (coeffPower q J r s (inst2 f V x) j) := by
  have src := coeff_power_unit Q D R S V j hQ hD hR
  refine (congrInst2 f (scalar_right_congr _ _ _ src.eqSymm) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scaled_product f _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hQ) (le_trans Common.one_le_two hq) hom).eqTrans ?_
  have pow := coeff_map_power f _ _ _ _ _ _ _ _ _ V j hom
  exact scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ hom.andE₂.andE₁ pow).eqTrans
    (coeff_power_unit _ _ _ _ _ _ hq hJ hr))

theorem jet_map_scaled_monomial_power (f : PTm 2) (q D R S J r s x N a i V j k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetScale q D N a
      (jetAct q D R S N (coeffPower q D R S (coeffUnit q D R S) k)
        (jetPower q D R S N (jetMonomial q D N i V) j))) ≐
      jetScale q J N a (jetAct q J r s N (coeffPower q J r s (coeffUnit q J r s) k)
        (jetPower q J r s N (jetMonomial q J N i (inst2 f V x)) j)) := by
  refine (jet_map_congr f _ _ (jet_scaled_monomial_power _ _ _ _ _ _ _ _ _ _ hq hD hR)).eqTrans ?_
  refine (jet_map_monomial f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_scaled_monomial_power _ _ _ _ _ _ _ _ _ _ hq hJ hr).eqSymm
  exact jet_monomial_congr _ _ _ (.eqRefl _)
    (coeff_map_scaled_power f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hq hJ hr hom)

#print axioms coeff_map_scaled_power
#print axioms jet_map_scaled_monomial_power

end LeanProofs.IPRA.Algebra.FiniteSeries
