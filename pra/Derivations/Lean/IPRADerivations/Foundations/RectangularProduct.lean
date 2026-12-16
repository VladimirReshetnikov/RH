import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Products of finite sums on a flattened rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtProductSum

open_ipra
open LeanProofs.IPRA (inst2_rowB oB oB_at rowB sum_scale_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

#print axioms sum_flat_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtProductSum
