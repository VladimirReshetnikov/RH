import IPRADerivations.Algebra.FiniteSeries.CoordinateScalarMap
import IPRADerivations.Algebra.FiniteSeries.ProjectedEquations
import IPRADerivations.Algebra.FiniteSeries.ModularScale
import IPRADerivations.Algebra.FiniteSeries.LinearFrobeniusUnique

/-! # Reduction of a parameter equation with error pW

Allow an arbitrary target relation and any coefficient projection
that preserves the ring operations. The target modulus kills pW.
Uniqueness then determines every coefficient of the reduced parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_scalar_error (q p D I R S r s N A B W : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I r s (pairT p I))
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd q D N B (jetScale q D N p W)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B := by
  have scale := hom_nat_scale_at _ _ _ _ _ _ p (hom_nat_scale_of_coeff_hom _ _ _ _ _ _ _ _ _ _ hq hp hom)
  refine (jet_map_congr projectBody N (pairT p I) eq).eqTrans ?_
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (jet_add_congr _ _ _ (.eqRefl _) ((jet_map_scale _ _ _ _ _ _ _ _ _ scale).eqTrans
    (jet_scale_modulus _ _ _ _ hp))).eqTrans ?_
  exact (jet_add_comm _ _ _ _ _).eqTrans (project_normalized _ _ _ _ hp)

theorem scalar_parameter_reduction (q p D I R S r s d e Y W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] le one I) (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I r s (pairT p I))
    (he : Γ ⊢[PRAAx] le one e) (low : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q D (succ d)
      (jetAdd q D (succ d) (indeterminateJet q D R S (succ d))
        (jetPower q D R S (succ d) Y (pw p e)))
      (jetScale q D (succ d) p W)) :
    Γ ⊢[PRAAx] projectJet p I (succ d) Y ≐
      linearFrobeniusSeries p I r s d (coeffUnit p I r s) e := by
  refine linear_frobenius_unique _ _ _ _ _ _ _ hp hi hr he
    (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low) ?_
  refine (project_scalar_error _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
    hq hom eq).eqTrans ?_
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ _ hom)
    (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom)

#print axioms project_scalar_error
#print axioms scalar_parameter_reduction

end LeanProofs.IPRA.Algebra.FiniteSeries
