import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiGramColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtResidueDecode

/-!
# Literal input bodies for composing Jacobi transforms

The two CRT coordinates of the original input are explicit parameters.
One slice holds its first coordinate fixed. Transforming the second
coordinate produces another signed input body on the first coordinate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTransformData

open_ipra
open JacobiGramColumn (character kernel kernel_at)
open CrtResidueDecode (decode subst_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed summand of one complete Jacobi transform. -/
def row (f : ZB) : ZB := ⟨rowB (kernel f).pos, rowB (kernel f).neg⟩

/-- One entry of the complete Jacobi transform of the input. -/
def transform (f : ZB) (m u x : PTm n) : ZT n := (row f).sum m (pairT u (pairT m x))

/-- Read a transform summand as the character times the input value. -/
theorem row_at (f : ZB) (m u j x : PTm n) :
    ZT.toZ Γ ((row f).val j (pairT u (pairT m x))) = ZT.toZ Γ (character m (u+j) * f.val j x) := by
  have read (s : PTm 3) : Γ ⊢[PRAAx] inst2 (rowB s) j (pairT u (pairT m x)) ≐ inst3 s u j (pairT m x) := by
    rw [inst2_rowB]
    exact congrInst3 s (fst_pair _ _) (.eqRefl j) (snd_pair _ _)
  have same := ZT.toZ_eq (Γ := Γ) (u := (row f).val j (pairT u (pairT m x)))
    (v := FiniteGramEnergy.entry (kernel f) u j (pairT m x))
    (congrAdd (read (kernel f).pos) (read (kernel f).neg).eqSymm)
  exact same.trans (kernel_at f m u j x)

@[simp] theorem subst_transform {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (m u x : PTm n) :
    (transform f m u x).subst σ = transform f (Syn.subst σ m) (Syn.subst σ u) (Syn.subst σ x) := by
  simp only [ZT.subst, transform, ZB.sum, subst_ap2, subst_pairT]

/-- A row read from the finite energy form is the original transform entry. -/
theorem transform_read (f : ZB) (m u x : PTm n) :
    let left := (kernel f).rows.val u (pairT m (pairT m x))
    let right := transform f m u x
    Γ ⊢[PRAAx] (left.pos ≐ right.pos) ⋏ (left.neg ≐ right.neg) :=
  .andI (oB_at (kernel f).pos u m (pairT m x)) (oB_at (kernel f).neg u m (pairT m x))

/-- Pack two CRT moduli, a fixed coordinate, and the original input parameter. -/
abbrev coordinates (m N a x : PTm n) := pairT (pairT m N) (pairT a x)

private abbrev mArg : PTm 2 := fstT (fstT (var 1))
private abbrev nArg : PTm 2 := sndT (fstT (var 1))
private abbrev coordinateArg : PTm 2 := fstT (sndT (var 1))
private abbrev dataArg : PTm 2 := sndT (sndT (var 1))

/-- The input restricted to a fixed first CRT coordinate. -/
def slice (f : ZB) : ZB :=
  ⟨inst2 f.pos (decode mArg nArg coordinateArg (var 0)) dataArg,
    inst2 f.neg (decode mArg nArg coordinateArg (var 0)) dataArg⟩

private theorem slice_part_at (f : PTm 2) (m N a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (inst2 f (decode mArg nArg coordinateArg (var 0)) dataArg) b (coordinates m N a x) ≐
      inst2 f (decode m N a b) x := by
  change Γ ⊢[PRAAx] Syn.subst ![b, coordinates m N a x] (inst2 f (decode mArg nArg coordinateArg (var 0)) dataArg) ≐ _
  simp only [mArg, nArg, coordinateArg, dataArg, subst_inst2, subst_decode, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine congrInst2 f ?_ (ct_ss _ _ _)
  ipra_congr (decode (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [ct_ff _ _ _, ct_sf _ _ _, ct_fs _ _ _, .eqRefl b] using [subst_decode]

/-- Reading the slice at the free coordinate recovers the corresponding original input entry. -/
theorem slice_at (f : ZB) (m N a b x : PTm n) :
    let left := (slice f).val b (coordinates m N a x)
    let right := f.val (decode m N a b) x
    Γ ⊢[PRAAx] (left.pos ≐ right.pos) ⋏ (left.neg ≐ right.neg) :=
  .andI (slice_part_at f.pos m N a b x) (slice_part_at f.neg m N a b x)

/-- The input on the first coordinate after transforming the second coordinate. -/
def projected (f : ZB) : ZB :=
  let value := transform (slice f) nArg coordinateArg (coordinates mArg nArg (var 0) dataArg)
  ⟨value.pos, value.neg⟩

/-- A projected input value is the cofactor transform of the corresponding literal slice. -/
theorem projected_at (f : ZB) (m N a v x : PTm n) :
    let left := (projected f).val a (coordinates m N v x)
    let right := transform (slice f) N v (coordinates m N a x)
    Γ ⊢[PRAAx] (left.pos ≐ right.pos) ⋏ (left.neg ≐ right.neg) := by
  intro left right
  have mRead := ct_ff (Γ := Γ) m N (pairT v x)
  have nRead := ct_sf (Γ := Γ) m N (pairT v x)
  have coordinateRead := ct_fs (Γ := Γ) (pairT m N) v x
  have dataRead := ct_ss (Γ := Γ) (pairT m N) v x
  have packed := congrPairT (congrPairT mRead nRead) (congrPairT (.eqRefl a) dataRead)
  have arg := congrPairT coordinateRead (congrPairT nRead packed)
  simp only [left, right, projected, ZB.val, transform, ZB.sum, inst2, subst_ap2, subst_pairT,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    mArg, nArg, coordinateArg, dataArg, coordinates]
  exact .andI (congrAp2 (sumF (row (slice f)).pos) nRead arg) (congrAp2 (sumF (row (slice f)).neg) nRead arg)

#print axioms transform_read
#print axioms row_at
#print axioms slice_at
#print axioms projected_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTransformData
