import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKeyedMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentBudget

/-! # Allocate a single moment budget among the four pair scans

The two diagonal scans and the two mixed scans may spend different
amounts. Their sum controls the approximate moment. An entrywise
comparison transfers this bound to the original matrix family. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy.KeyedTerms

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_nonnegative natCode_order
  add_monotone)
open RationalAlgebra (multiply_add)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X : PTm 2} {s M x d : PTm n} (a : KeyedTerms n) (v : KeyedScans n) (p : Allocation n)

def Allocation.total (b : Allocation n) := b.re+b.im+(b.rePairs+b.imPairs)

theorem moment_of_scans (h : Γ ⊢[PRAAx] a.allocated v M s d d p) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (secondMoment a.family s M (a.arg s)))
      (natCode p.total) := by
  have cost := a.allocated_costs h
  have est := multiply_monotone _ _ _ (natCode_nonnegative d) (a.split (Γ := Γ) M s)
  exact transitive (rationalLE_congr (.eqRefl _) (multiply_add _ _ _) est)
    (rationalLE_congr (.eqRefl _) (natCode_add _ _)
      (add_monotone _ _ _ _ cost.andE₁ cost.andE₂))

theorem approximate_moment (hd : Γ ⊢[PRAAx] le one d)
    (room : Γ ⊢[PRAAx] le p.total ((d+num 3)*(s*s)))
    (h : Γ ⊢[PRAAx] a.allocated v M s d d p)
    (gap : Γ ⊢[PRAAx] levelRadius (differences X a.family) s M
      (differenceData s x (a.arg s)) one (d*succ M)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (secondMoment X s M x))
      (natCode ((d+num 9)*s*s)) := by
  have main := transitive (a.moment_of_scans v p h) (natCode_order _ _ room)
  refine rationalLE_congr (.eqRefl _) ?_ (weighted_moment hd main (weighted_radius hd gap))
  exact GaussianRationalSyntheticBounds.natCode_congr (by ipra_ring)

#print axioms moment_of_scans
#print axioms approximate_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy.KeyedTerms
