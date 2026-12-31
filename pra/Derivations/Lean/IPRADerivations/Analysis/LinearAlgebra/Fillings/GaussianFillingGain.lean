import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingComparison
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergyProduct

/-! # A factorial bound for the Gaussian filling operator

Give each group j of columns one square matrix with total squared
entry norm at most Tⱼ. Write Dⱼ for the number of cells in the group
and Fⱼ for the product of its row factorials. The squared operator
norm on the retained fillings is at most ∏ⱼ (Fⱼ Tⱼ^Dⱼ / Dⱼ!). -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingOccupancy (assigned)
open GaussianMatrixEnergy (squaredGain squaredGain_mono)
open RationalArgmin (rationalLE)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A E W d M y N z R : PTm n} {g b : PTm 2}

theorem energyBounds_of_totals (g : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] energyBounds g D E W d M y N (energyProduct g b D d N M y z) := by
  unfold energyBounds
  ipra_enter [hq] with [hd,hn,he,mass] using
    [subst_fillingValid,subst_dimensions,subst_energyTotals,subst_energyProduct]
  exact groupedUpper_representatives g _ hd hn he hq mass

theorem squaredGain_energyProduct (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (he : Γ ⊢[PRAAx] dimensions E M N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) k k (energyProduct g b D d N M y z) :=
  squaredGain_of_energyBounds hd hn (energyProduct_nonnegative g D d N y mass) a h
    (energyBounds_of_totals g y hd hn he mass)

theorem squaredGain_of_energyProduct (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (he : Γ ⊢[PRAAx] dimensions E M N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z)
    (bound : Γ ⊢[PRAAx] rationalLE (energyProduct g b D d N M y z) R) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) k k R :=
  squaredGain_mono (squaredGain_energyProduct hd hn he a h mass) bound

#print axioms energyBounds_of_totals
#print axioms squaredGain_energyProduct
#print axioms squaredGain_of_energyProduct

end LeanProofs.IPRA.Analysis.GaussianFillingAction
