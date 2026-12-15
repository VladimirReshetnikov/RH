import IPRADerivations.Algebra.FiniteSeries.IsogenyResidue
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale

/-! # Lift the residue identity to a congruence of integral jets

The equality is between the projections of two integral series.
Determining a generator of the projection kernel is a separate step. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem isogeny_parameter_congruence (p d D I R S r s P K t A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (data : Γ ⊢[PRAAx] isogenyReduction (pw p (d+d)) p D I R S r s P K t)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (hm : Γ ⊢[PRAAx] le two m)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (coeffUnit p I r s)) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    let Z := jetAdd q D (succ d) (indeterminateJet q D R S (succ d)) (jetPower q D R S (succ d) Y m)
    Γ ⊢[PRAAx] jetVanish q D (succ d) Y one ⋏
      projectJet p I (succ d) Y ≐ projectJet p I (succ d) Z := by
  have answer := isogeny_residue_of_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd data eq hm red
  unfold isogenyReduction at data
  ipra_rcases data as ⟨_,_,_,_,_,_,_,hom,_,_,_⟩
  refine .andI answer.andE₁ (answer.andE₂.eqTrans (Prf.eqTrans ?_
    (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm))
  exact jet_add_congr _ _ _ (jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm
    (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm

#print axioms isogeny_parameter_congruence

end LeanProofs.IPRA.Algebra.FiniteSeries
