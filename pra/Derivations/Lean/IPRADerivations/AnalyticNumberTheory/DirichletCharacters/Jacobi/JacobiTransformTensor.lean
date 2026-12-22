import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiTransformData
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiCrtKernel

/-!
# Composition of the Jacobi transform at coprime moduli

The complete transform at a decoded output index is the transform in the
first coordinate of the inputs already transformed in the second coordinate.
The equality uses arbitrary signed input bodies and the literal CRT decoder.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTransformTensor

open_ipra
open JacobiTransformData (row row_at transform coordinates slice slice_at projected projected_at)
open JacobiGramColumn (character)
open CrtResidueDecode (decode subst_decode decodedBody decoded_body_at sum_decoded_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_value {a b : ZT n} (pos : Γ ⊢[PRAAx] a.pos ≐ b.pos) (neg : Γ ⊢[PRAAx] a.neg ≐ b.neg) :
    ZT.toZ Γ a = ZT.toZ Γ b := ZT.toZ_eq (congrAdd pos neg.eqSymm)

private abbrev decodedKernel (f : ZB) : ZB3 := ⟨decodedBody (row f).pos, decodedBody (row f).neg⟩
private abbrev decodedColumn (f : ZB) : ZB := ⟨colB (decodedKernel f).pos, colB (decodedKernel f).neg⟩

private abbrev decodedData (m N u v x : PTm n) := pairT (pairT m N) (pairT (decode m N u v) (pairT (m*N) x))
private abbrev leftParam (m N a u v x : PTm n) := pairT a (decodedData m N u v x)
private abbrev rightParam (m N a v x : PTm n) := pairT v (pairT N (coordinates m N a x))

private theorem decoded_value (f : ZB) (m N a b u v x : PTm n) :
    ZT.toZ Γ ((decodedColumn f).val b (leftParam m N a u v x)) =
      ZT.toZ Γ ((row f).val (decode m N a b) (pairT (decode m N u v) (pairT (m*N) x))) := by
  have read (s : PTm 2) : Γ ⊢[PRAAx] inst2 (colB (decodedBody s)) b (leftParam m N a u v x) ≐
      inst2 s (decode m N a b) (pairT (decode m N u v) (pairT (m*N) x)) := by
    rw [inst2_colB]
    exact (congrInst3 (decodedBody s) (.eqRefl b) (fst_pair _ _) (snd_pair _ _)).eqTrans
      (decoded_body_at s m N a b (pairT (decode m N u v) (pairT (m*N) x)))
  exact same_value (read (row f).pos) (read (row f).neg)

private theorem tensor_entry (f : ZB) (m N a b u v x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b N)
    (hu : Γ ⊢[PRAAx] lt u m) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] ZT.eq ((decodedColumn f).val b (leftParam m N a u v x))
      ((SignedGridProduct.scaleBody (row (slice f))).val b
        (SignedGridProduct.scaleData (character m (u+a)) (rightParam m N a v x))) := by
  have factor := JacobiCrtKernel.kernel_crt m N a b u v hm hN coprime ha hb hu hv
  have product : ZT.toZ Γ (character (m*N) (decode m N u v+decode m N a b)) =
      ZT.toZ Γ (character m (u+a) * character N (v+b)) := same_value factor.andE₁ factor.andE₂
  have s := slice_at (Γ := Γ) f m N a b x
  have sliceRead := same_value s.andE₁ s.andE₂
  have w := SignedGridProduct.scale_body_at (Γ := Γ) (row (slice f)) b
    (rightParam m N a v x) (character m (u+a))
  have concreteW := same_value w.andE₁ w.andE₂
  apply ZT.derive
  rw [decoded_value, row_at, concreteW, ZT.toZ_mul, ZT.toZ_mul, product]
  change ZT.toZ Γ (character m (u+a) * character N (v+b)) * ZT.toZ Γ (f.val (decode m N a b) x) =
    ZT.toZ Γ (character m (u+a)) * ZT.toZ Γ ((row (slice f)).val b (pairT v (pairT N (coordinates m N a x))))
  rw [row_at, ZT.toZ_mul, ZT.toZ_mul, sliceRead]
  ring

private theorem tensor_column (f : ZB) (m N a u v x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (ha : Γ ⊢[PRAAx] lt a m) (hu : Γ ⊢[PRAAx] lt u m) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] ZT.eq ((decodedKernel f).cols.val a (pairT N (decodedData m N u v x)))
      ((row (projected f)).val a (pairT u (pairT m (coordinates m N v x)))) := by
  let src := leftParam m N a u v x
  let arg := rightParam m N a v x
  let dst := SignedGridProduct.scaleData (character m (u+a)) arg
  have exchanged : ZT.toZ Γ ((decodedKernel f).cols.val a (pairT N (decodedData m N u v x))) =
      ZT.toZ Γ ((decodedColumn f).sum N src) :=
    same_value (pB_at (decodedKernel f).pos a N (decodedData m N u v x))
      (pB_at (decodedKernel f).neg a N (decodedData m N u v x))
  have moved := ZB.toZ_sum_congr (Γ := Γ) (decodedColumn f) (SignedGridProduct.scaleBody (row (slice f))) src dst N
    (by
      ipra_enter [hb] with [hm, hN, ha, hu, hv] using [src, dst, arg, leftParam, rightParam, decodedData,
        SignedGridProduct.scaleData, coordinates, ZB.val, ZT.subst, subst_decode]
      let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
      have unit : Δ ⊢[PRAAx] gcd (Syn.shift m) (Syn.shift N) ≐ one :=
        (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop coprime).wk
      exact tensor_entry f (Syn.shift m) (Syn.shift N) (Syn.shift a) (var 0) (Syn.shift u) (Syn.shift v)
        (Syn.shift x) hm hN unit ha hb hu hv)
  have factored := SignedGridProduct.toZ_sum_scale (Γ := Γ) (row (slice f)) N arg (character m (u+a))
  have projectedRead := projected_at (Γ := Γ) f m N a v x
  have r := same_value projectedRead.andE₁ projectedRead.andE₂
  apply ZT.derive
  rw [exchanged, moved, factored, row_at, ZT.toZ_mul, r]
  rfl

/-- The transform at a decoded index is obtained by transforming each coordinate in turn. -/
theorem transform_tensor (f : ZB) (m N u v x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (hu : Γ ⊢[PRAAx] lt u m) (hv : Γ ⊢[PRAAx] lt v N) :
    ZT.toZ Γ (transform f (m*N) (decode m N u v) x) =
      ZT.toZ Γ (transform (projected f) m u (coordinates m N v x)) := by
  let data := decodedData m N u v x
  let src := pairT N data
  let dst := pairT u (pairT m (coordinates m N v x))
  let original := pairT (decode m N u v) (pairT (m*N) x)
  have first : ZT.toZ Γ (transform f (m*N) (decode m N u v) x) =
      ZT.toZ Γ ((decodedKernel f).rows.sum N (pairT m data)) := same_value
    (sum_decoded_grid (row f).pos m N original hm hN coprime)
    (sum_decoded_grid (row f).neg m N original hm hN coprime)
  have exchange := ZB3.toZ_fubini (Γ := Γ) (decodedKernel f) N m data
  have last := ZB.toZ_sum_congr (Γ := Γ) (decodedKernel f).cols (row (projected f)) src dst m
    (by
      ipra_enter [ha] with [hm, hN, hu, hv] using [src, dst, data, decodedData, coordinates, ZB.val, ZT.subst, subst_decode]
      let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
      have unit : Δ ⊢[PRAAx] gcd (Syn.shift m) (Syn.shift N) ≐ one :=
        (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop coprime).wk
      exact tensor_column f (Syn.shift m) (Syn.shift N) (var 0) (Syn.shift u) (Syn.shift v) (Syn.shift x)
        hm hN unit ha hu hv)
  exact first.trans (exchange.trans last)

#print axioms transform_tensor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTransformTensor
