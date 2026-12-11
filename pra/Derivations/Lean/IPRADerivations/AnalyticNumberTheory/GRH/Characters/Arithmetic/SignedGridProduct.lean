import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtProductSum
import IPRADerivations.Foundations.SignedSums

/-!
# Products of signed folds on a flattened rectangle

The product of two signed sums is a single signed sum over the flattened
rectangle of index pairs. This form makes the next interchange an ordinary
finite Fubini step even when each factor already depends on a row index.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct

open_ipra
open CrtProductSum (rectangularBody rectangular_body_at sum_flat_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev flatPart (f g : PTm 2) := BlockSum.flatB (rectangularBody f g)

/-- Product of the values at the remainder and quotient coordinates. -/
def body (f g : ZB) : ZB :=
  ⟨addBody (flatPart f.pos g.pos) (flatPart f.neg g.neg),
    addBody (flatPart f.pos g.neg) (flatPart f.neg g.pos)⟩

private theorem flat_part_at (f g : PTm 2) (i m x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (flatPart f g) i (pairT m (pairT x y)) ≐ inst2 f (rem i m) x * inst2 g (quo i m) y :=
  (BlockSum.flat_at (rectangularBody f g) i m (pairT x y)).eqTrans
    (rectangular_body_at f g (quo i m) (rem i m) x y)

/-- Both natural parts of the flattened signed product are the parts of the pointwise product. -/
theorem body_at (f g : ZB) (i m x y : PTm n) :
    let packed := (body f g).val i (pairT m (pairT x y))
    let product := f.val (rem i m) x * g.val (quo i m) y
    Γ ⊢[PRAAx] (packed.pos ≐ product.pos) ⋏ (packed.neg ≐ product.neg) := by
  simp only [ZB.val, body, inst2_addBody]
  exact .andI (congrAdd (flat_part_at f.pos g.pos i m x y) (flat_part_at f.neg g.neg i m x y))
    (congrAdd (flat_part_at f.pos g.neg i m x y) (flat_part_at f.neg g.pos i m x y))

/-- The signed sum of the product body equals the product of the two original sums. -/
theorem sum_eq (f g : ZB) (m N x y : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    ZT.toZ Γ ((body f g).sum (N*m) (pairT m (pairT x y))) = ZT.toZ Γ (f.sum m x) * ZT.toZ Γ (g.sum N y) := by
  let data := pairT m (pairT x y)
  have factor (u v : PTm 2) := sum_flat_product u v m N x y hm
  have positive := (sum_add (flatPart f.pos g.pos) (flatPart f.neg g.neg) (N*m) data).eqTrans
    (congrAdd (factor f.pos g.pos) (factor f.neg g.neg))
  have negative := (sum_add (flatPart f.pos g.neg) (flatPart f.neg g.pos) (N*m) data).eqTrans
    (congrAdd (factor f.pos g.neg) (factor f.neg g.pos))
  simp only [ZB.toZ_sum, body]
  rw [natEq positive, natEq negative]
  ipra_simps
  ring

#print axioms body_at
#print axioms sum_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct
