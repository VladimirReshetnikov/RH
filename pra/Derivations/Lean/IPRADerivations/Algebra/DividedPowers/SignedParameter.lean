import IPRADerivations.Algebra.DividedPowers.SignedScalar
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # Negative integer multiples in a coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairNegativeMultiple (m h : PTm n) := pairT (m * sndT h) (m * fstT h)
ipra_subst pairNegativeMultiple

variable [Coefficients] [ModularCoefficients] (c : TableContext Γ)

theorem pair_negative_multiple (m h : PTm n) :
    let L := fun z => constantTable c (pairImage c.q c.F c.R c.S z)
    L (pairNegativeMultiple m h) = -(tableScalar c m * L h) := by
  dsimp only [pairNegativeMultiple]
  rw [pair_image_value,pair_image_difference,scalar_times,scalar_times]
  ring

theorem pair_negative_numeral (m : ℕ) (h : PTm n) :
    let L := fun z => constantTable c (pairImage c.q c.F c.R c.S z)
    L (pairNegativeMultiple (num m) h) = -(m * L h) := by
  simpa only [table_scalar_num] using pair_negative_multiple c (num m) h

#print axioms pair_negative_multiple
#print axioms pair_negative_numeral

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
