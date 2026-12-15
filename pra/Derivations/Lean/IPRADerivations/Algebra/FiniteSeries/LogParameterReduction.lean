import IPRADerivations.Algebra.FiniteSeries.ScalarParameterReduction
import IPRADerivations.Algebra.FiniteSeries.LogWeightProjection

/-! # Project the logarithmic sum through a parameter equation

Only the first outer coefficient survives. If the parameter equation
has error pW, the remaining power is a power of the linear Frobenius
series in the target algebra, including when its relation is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_log_outer_sum_at (p h D I R S r s U d Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p h) D R S p I r s (pairT p I)) :
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] projectJet p I (succ d) (logOuterSum p h D R S (succ d) d U Y χ ω) ≐
      jetAct p I r s (succ d) (scalarVector p I one C)
        (jetPower p I r s (succ d) (projectJet p I (succ d) Y) (p+one)) := by
  have scale := hom_nat_scale_at _ _ _ _ _ _ p
    (hom_nat_scale_of_coeff_hom _ _ _ _ _ _ _ _ _ _ (pw_one_le hp h) hp hom)
  refine (jet_map_log_outer_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom scale).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (project_body _ _ _)
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (succ_eq_add_one _))

theorem project_log_frobenius (p h D I R S r s U d e Y W χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] le one I) (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p h) D R S p I r s (pairT p I))
    (he : Γ ⊢[PRAAx] le one e) (low : Γ ⊢[PRAAx] jetVanish (pw p h) D (succ d) Y one)
    (eq : let q := pw p h
      Γ ⊢[PRAAx] Y ≐ jetAdd q D (succ d)
        (jetAdd q D (succ d) (indeterminateJet q D R S (succ d)) (jetPower q D R S (succ d) Y (pw p e)))
        (jetScale q D (succ d) p W)) :
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    let L := linearFrobeniusSeries p I r s d (coeffUnit p I r s) e
    Γ ⊢[PRAAx] projectJet p I (succ d) (logOuterSum p h D R S (succ d) d U Y χ ω) ≐
      jetAct p I r s (succ d) (scalarVector p I one C) (jetPower p I r s (succ d) L (succ p)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have red := scalar_parameter_reduction _ _ _ _ _ _ _ _ _ _ _ _ hp (pw_one_le pos h)
    hi hr hom he low eq
  refine (project_log_outer_sum_at _ _ _ _ _ _ _ _ _ _ _ _ _ pos hom).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_congr _ _ _ _ _ red (succ_eq_add_one _).eqSymm)

#print axioms project_log_outer_sum_at
#print axioms project_log_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
