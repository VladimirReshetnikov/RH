import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtTwist
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Products of residue sums at coprime moduli

A complete sum of `f(k mod m, x) * g(k mod N, y)` at coprime positive moduli
`m` and `N` factors as the product of the separate sums. The CRT transport
already used for the twisted character tables gives the reindexing.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtProductSum

open_ipra
open LeanProofs.IPRA (inst2_rowB oB oB_at rowB sum_scale_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product of two residue bodies, with parameter `⟨⟨m,N⟩,⟨x,y⟩⟩`. -/
def productBody (f g : PTm 2) : PTm 2 :=
  inst2 f (rem (var 0) (fstT (fstT (var 1)))) (fstT (sndT (var 1))) *
    inst2 g (rem (var 0) (sndT (fstT (var 1)))) (sndT (sndT (var 1)))

theorem product_body_at (f g : PTm 2) (i m N x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (productBody f g) i (pairT (pairT m N) (pairT x y)) ≐
      inst2 f (rem i m) x * inst2 g (rem i N) y := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT (pairT m N) (pairT x y)] (productBody f g) ≐ _
  simp only [productBody, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, subst_ap2,
    rem, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul
    (congrInst2 f (congrAp2 remF (.eqRefl i) (ct_ff _ _ _)) (ct_fs _ _ _))
    (congrInst2 g (congrAp2 remF (.eqRefl i) (ct_sf _ _ _)) (ct_ss _ _ _))

/-- The separated product `f(a,x)g(b,y)` at `(b,a,⟨x,y⟩)`. -/
def rectangularBody (f g : PTm 2) : PTm 3 :=
  inst2 f (var 1) (fstT (var 2)) * inst2 g (var 0) (sndT (var 2))

theorem rectangular_body_at (f g : PTm 2) (b a x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (rectangularBody f g) b a (pairT x y) ≐ inst2 f a x * inst2 g b y := by
  change Γ ⊢[PRAAx] Syn.subst ![b, a, pairT x y] (rectangularBody f g) ≐ _
  simp only [rectangularBody, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact congrMul (congrInst2 f (.eqRefl a) (fst_pair _ _)) (congrInst2 g (.eqRefl b) (snd_pair _ _))

private theorem row_product (f g : PTm 2) (b m x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (rectangularBody f g)) b (pairT m (pairT x y)) ≐
      inst2 g b y * ap2 (sumF f) m x := by
  let data := pairT b (pairT x y)
  refine (oB_at (rectangularBody f g) b m (pairT x y)).eqTrans
    (sum_scale_bounded (rowB (rectangularBody f g)) f m (inst2 g b y) x data ?_)
  ipra_enter [_ha] using [data]
  rw [inst2_rowB]
  ipra_rw [fst_pair (Syn.shift b) _, snd_pair (Syn.shift b) _,
    rectangular_body_at f g (Syn.shift b) (var 0) (Syn.shift x) (Syn.shift y),
    mul_comm (inst2 f (var 0) (Syn.shift x)) (inst2 g (Syn.shift b) (Syn.shift y))]

/-- The sum over the flattened rectangular product is the product of the separate sums. -/
theorem sum_flat_product (f g : PTm 2) (m N x y : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] ap2 (sumF (BlockSum.flatB (rectangularBody f g))) (N*m) (pairT m (pairT x y)) ≐
      ap2 (sumF f) m x * ap2 (sumF g) N y := by
  refine (BlockSum.flatten (rectangularBody f g) hm).eqTrans
    (sum_scale_bounded (oB (rectangularBody f g)) g N (ap2 (sumF f) m x) y (pairT m (pairT x y)) ?_)
  ipra_enter [_hb]
  ipra_rw [row_product f g (var 0) (Syn.shift m) (Syn.shift x) (Syn.shift y),
    mul_comm (inst2 g (var 0) (Syn.shift y)) (ap2 (sumF f) (Syn.shift m) (Syn.shift x))]

/-- The complete residue sum of two separated factors equals the product of their sums. -/
theorem sum_product (f g : PTm 2) (m N x y : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (coprime : Γ ⊢[PRAAx] gcd m N ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (productBody f g)) (m*N) (pairT (pairT m N) (pairT x y)) ≐
      ap2 (sumF f) m x * ap2 (sumF g) N y := by
  let row := rectangularBody f g
  let data := pairT (pairT m N) (pairT x y)
  let flattenedData := pairT m (pairT x y)
  refine (sum_congr_bounded (productBody f g) (crtB (BlockSum.flatB row)) data
    (pairT (pairT m N) flattenedData) (m*N) ?_).eqTrans ?_
  · ipra_enter [_hi] with [hm] using [row, data, flattenedData]
    let i : PTm (n+1) := var 0
    let M := Syn.shift m
    let L := Syn.shift N
    let X := Syn.shift x
    let Y := Syn.shift y
    let j := rem i M + M * rem i L
    have digits := crt_sig_rq hm i L
    ipra_rw [product_body_at f g i M L X Y,
      crtB_at (BlockSum.flatB row) i M L (pairT M (pairT X Y)),
      BlockSum.flat_at row j M (pairT X Y),
      rectangular_body_at f g (quo j M) (rem j M) X Y, digits.andE₁, digits.andE₂]
  · ipra_rw [crt_transport hm hN coprime (BlockSum.flatB row) flattenedData, mul_comm m N]
    exact sum_flat_product f g m N x y hm

#print axioms sum_product
#print axioms sum_flat_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtProductSum
