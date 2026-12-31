import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGain
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergyWeight
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.RationalFactorialExponentialBound

/-! # A single exponential estimate for a grouped filling operator

The total mass is the sum of the energy bounds, one per group.
The degree counts every cell, including all repeated uses of a group.
Only the row factorials and the degree enter the final coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 19200

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianFillingOccupancy (assigned)
open GaussianMatrixEnergy (squaredGain)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (scalarSum)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply)
open RationalFactorialProduct (weight sum_right exponential_bound)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativeFiniteSums (sum_nonnegative)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D A E W d M y N z X Q C Z K U V P B : PTm n} {g b : PTm 2}

def rowFactor (g : PTm 2) (D d M N y : PTm n) :=
  ap2 (prodF (groupFactorials g)) M (groupParameters D d N y)

def growthFactor (g : PTm 2) (D d M N y C Z : PTm n) :=
  fraction (rowFactor g D d M N y * pw C (heightSum D d)) (pw Z (heightSum D d))

ipra_subst rowFactor
ipra_subst growthFactor

theorem total_energy_nonnegative (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] rationalLE scalarZero (sum b M z) :=
  rationalLE_congr (.eqRefl _) (sum_right b M zero z)
    (sum_nonnegative _ _ _ (energyRows zero mass))

theorem squaredGain_weight (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (he : Γ ⊢[PRAAx] dimensions E M N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) k k
      (weight (rowFactor g D d M N y) (sum b M z) (heightSum D d)) :=
  squaredGain_of_energyProduct hd hn he a h mass (energyProduct_le_weight D N a mass)

theorem squaredGain_exponential (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (he : Γ ⊢[PRAAx] dimensions E M N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] le one C)
    (hz : Γ ⊢[PRAAx] le one Z) (hb : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one V)
    (total : Γ ⊢[PRAAx] rationalLE (sum b M z) (fraction X Q))
    (degree : Γ ⊢[PRAAx] le (heightSum D d) K)
    (radius : Γ ⊢[PRAAx] le ((X*Z)*V) (U*(Q*C)))
    (bound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint U V) K) P B) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) k k
      (multiply (growthFactor g D d M N y C Z) (fraction P B)) :=
  GaussianMatrixEnergy.squaredGain_mono (squaredGain_weight hd hn he a h mass)
    (exponential_bound _ hq hc hz hb hv (total_energy_nonnegative mass) total degree radius bound)

#print axioms subst_rowFactor
#print axioms subst_growthFactor
#print axioms total_energy_nonnegative
#print axioms squaredGain_weight
#print axioms squaredGain_exponential

end LeanProofs.IPRA.Analysis.GaussianFillingAction
