import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantScalarOrder
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SpecializeTactic

/-! A finite array whose interior scores cannot dominate their neighbors
attains its maximum on the boundary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBoundaryMaximum

open_ipra
open GaussianDominantScalarOrder (unnegate_le)
open RationalArgmin (selected selected_spec selected_minimal rationalLE rationalLE_congr transitive)
open RationalValueBounds (negate subst_negate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def negativeF (f : PR 2) : PR 2 :=
  PTm.toPR (negate (ap2 f (var 0) (var 1)) : PTm 2)

private theorem negative_at (f : PR 2) (i x : PTm n) :
    Γ ⊢[PRAAx] ap2 (negativeF f) i x ≐ negate (ap2 f i x) := by
  change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app (negativeF f) ![i, x] ≐ _
  simpa only [negativeF, subst_negate, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using toPR_eq (Γ := Γ) (negate (ap2 f (var 0) (var 1)) : PTm 2) ![i, x]

/-- The original rational minimizer applied to the negated score. -/
def maximizer (f : PR 2) (K x : PTm n) : PTm n := selected (negativeF f) K x

theorem maximizer_in_range (f : PR 2) (K x : PTm n) :
    Γ ⊢[PRAAx] le (maximizer f K x) K :=
  selected_spec (negativeF f) K x

theorem maximal (f : PR 2) (K x i : PTm n) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] rationalLE (ap2 f i x) (ap2 f (maximizer f K x) x) :=
  unnegate_le _ _ (rationalLE_congr (negative_at f (maximizer f K x) x) (negative_at f i x)
    (selected_minimal (negativeF f) K i x hi))

def neighborsIn (r l u d : PTm 2) (K i x : PTm n) : Fm PTm n :=
  le (inst2 r i x) K ⋏ (le (inst2 l i x) K ⋏ (le (inst2 u i x) K ⋏ le (inst2 d i x) K))

def neighborBounds (f : PR 2) (r l u d : PTm 2) (i x : PTm n) : Fm PTm n :=
  let m := ap2 f i x
  rationalLE (ap2 f (inst2 r i x) x) m ⋏ (rationalLE (ap2 f (inst2 l i x) x) m ⋏
    (rationalLE (ap2 f (inst2 u i x) x) m ⋏ rationalLE (ap2 f (inst2 d i x) x) m))

ipra_subst neighborsIn
ipra_subst neighborBounds

/-- At an interior index all four neighbors exist, and some neighbor
has a strictly larger score. -/
def interiorGrowth (f : PR 2) (edge r l u d : PTm 2) (K x : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift K) ⟶ neg (inst2 edge (var 0) (Syn.shift x) ≐ one) ⟶
    (neighborsIn r l u d (Syn.shift K) (var 0) (Syn.shift x) ⋏
      neg (neighborBounds f r l u d (var 0) (Syn.shift x))))

/-- An upper bound at every marked boundary index. -/
def boundaryUpper (f : PR 2) (edge : PTm 2) (K x B : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift K) ⟶ (inst2 edge (var 0) (Syn.shift x) ≐ one) ⟶
    rationalLE (ap2 f (var 0) (Syn.shift x)) (Syn.shift B))

/-- The computed maximizing index is on the boundary. -/
theorem maximizer_on_boundary (f : PR 2) (edge r l u d : PTm 2) (K x : PTm n)
    (growth : Γ ⊢[PRAAx] interiorGrowth f edge r l u d K x) :
    Γ ⊢[PRAAx] inst2 edge (maximizer f K x) x ≐ one := by
  let i := maximizer f K x
  have ri := maximizer_in_range (Γ := Γ) f K x
  ipra_cases (eq_or_ne (Γ := Γ) (inst2 edge i x) one) as [boundary, inside] with [growth, ri]
  · exact boundary
  · unfold interiorGrowth at growth
    ipra_specialize growth at i as formed with [ri, inside] using [subst_neighborsIn, subst_neighborBounds]
    ipra_rcases formed as ⟨inRange, impossible⟩
    unfold neighborsIn at inRange
    ipra_rcases inRange as ⟨right, left, up, down⟩
    exact .botE _ (impossible.impE (.andI (maximal f K x _ right)
      (.andI (maximal f K x _ left) (.andI (maximal f K x _ up) (maximal f K x _ down)))))

/-- Bound the whole finite array by an upper bound on its boundary. -/
theorem boundary_maximum (f : PR 2) (edge r l u d : PTm 2) (K x B i : PTm n)
    (hi : Γ ⊢[PRAAx] le i K)
    (growth : Γ ⊢[PRAAx] interiorGrowth f edge r l u d K x)
    (bound : Γ ⊢[PRAAx] boundaryUpper f edge K x B) :
    Γ ⊢[PRAAx] rationalLE (ap2 f i x) B := by
  let j := maximizer f K x
  have jRange := maximizer_in_range (Γ := Γ) f K x
  have edgeAt := maximizer_on_boundary f edge r l u d K x growth
  unfold boundaryUpper at bound
  ipra_specialize bound at j as paid with [jRange, edgeAt]
  exact transitive (maximal f K x i hi) paid

#print axioms maximizer_on_boundary
#print axioms boundary_maximum

end LeanProofs.IPRA.Analysis.RationalBoundaryMaximum
