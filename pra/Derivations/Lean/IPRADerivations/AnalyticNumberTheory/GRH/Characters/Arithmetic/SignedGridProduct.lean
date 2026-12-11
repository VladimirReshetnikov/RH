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

private abbrev scalePart (f : PTm 2) : PTm 2 := fstT (var 1) * inst2 f (var 0) (sndT (var 1))

/-- Parameters for the pointwise product by a constant signed term. -/
abbrev scaleData (c : ZT n) (x : PTm n) := pairT (pairT c.pos x) (pairT c.neg x)

/-- The pointwise product by the signed scalar carried in the parameters. -/
def scaleBody (f : ZB) : ZB :=
  ⟨LeanProofs.IPRA.mixB (scalePart f.pos) (scalePart f.neg), LeanProofs.IPRA.mixB (scalePart f.neg) (scalePart f.pos)⟩

private theorem scale_part_at (f : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalePart f) i (pairT c x) ≐ c*inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT c x] (scalePart f) ≐ _
  simp only [scalePart, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (congrInst2 f (.eqRefl i) (snd_pair _ _))

/-- At each index the scaled signed body has exactly the natural product parts. -/
theorem scale_body_at (f : ZB) (i x : PTm n) (c : ZT n) :
    let v := (scaleBody f).val i (scaleData c x)
    let product := c * f.val i x
    Γ ⊢[PRAAx] (v.pos ≐ product.pos) ⋏ (v.neg ≐ product.neg) := by
  intro v product
  exact .andI ((LeanProofs.IPRA.mix_at _ _ i (pairT c.pos x) (pairT c.neg x)).eqTrans
      (congrAdd (scale_part_at f.pos i c.pos x) (scale_part_at f.neg i c.neg x)))
    ((LeanProofs.IPRA.mix_at _ _ i (pairT c.pos x) (pairT c.neg x)).eqTrans
      (congrAdd (scale_part_at f.neg i c.pos x) (scale_part_at f.pos i c.neg x)))

private theorem sum_scale_part (f : PTm 2) (N c x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scalePart f)) N (pairT c x) ≐ c*ap2 (sumF f) N x := by
  refine sum_scale_bounded (scalePart f) f N c x (pairT c x) ?_
  ipra_enter [_hi]
  exact scale_part_at f (var 0) (Syn.shift c) (Syn.shift x)

/-- The signed scalar can be taken outside the sum of the scaled body. -/
theorem toZ_sum_scale (f : ZB) (N x : PTm n) (c : ZT n) :
    ZT.toZ Γ ((scaleBody f).sum N (scaleData c x)) = ZT.toZ Γ c * ZT.toZ Γ (f.sum N x) := by
  have positive := (LeanProofs.IPRA.sum_mix (Γ := Γ) (scalePart f.pos) (scalePart f.neg) N
    (pairT c.pos x) (pairT c.neg x)).eqTrans
      (congrAdd (sum_scale_part f.pos N c.pos x) (sum_scale_part f.neg N c.neg x))
  have negative := (LeanProofs.IPRA.sum_mix (Γ := Γ) (scalePart f.neg) (scalePart f.pos) N
    (pairT c.pos x) (pairT c.neg x)).eqTrans
      (congrAdd (sum_scale_part f.neg N c.pos x) (sum_scale_part f.pos N c.neg x))
  simp only [ZB.sum, scaleBody, scaleData, ZT.toZ]
  rw [natEq positive, natEq negative]
  ipra_simps
  ring

#print axioms body_at
#print axioms sum_eq
#print axioms scale_body_at
#print axioms toZ_sum_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct
