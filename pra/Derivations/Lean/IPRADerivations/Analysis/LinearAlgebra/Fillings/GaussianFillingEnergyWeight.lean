import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupSize
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.PairedFactorialWeight

/-! # A single factorial weight for the grouped energy product

Every box contributes once to the total degree. The product of
row factorials within groups is retained in the coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open GaussianFillingOccupancy (assigned)
open RationalArgmin (rationalLE)
open RationalFactorialProduct (weight paired)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A E W d M y z : PTm n} {g b : PTm 2}

theorem energyProduct_le_weight (D N : PTm n) (a : Γ ⊢[PRAAx] assigned g d M y A W)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] rationalLE (energyProduct g b D d N M y z)
      (weight (ap2 (prodF (groupFactorials g)) M (groupParameters D d N y))
        (RationalFiniteSum.sum b M z) (heightSum D d)) :=
  paired _ _ _ _ _ _ (energyRows _ mass) (energy_degree D N z a)

#print axioms energyProduct_le_weight

end LeanProofs.IPRA.Analysis.GaussianFillingAction
