import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedMatrixAction
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedLinearFactor
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedCoordinateProjection

/-! # Reading one input coordinate through a left inverse

The forward matrix may be rectangular. To recover coordinate k, it
suffices to know one regular row whose products with the columns are
the constants δ(k,j). All three families have independent input data. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedRowRecovery

open_ipra

open GaussianConstantName (constantF)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_data_congr subst_crossEquivalent)
open GaussianNamedCoordinateProjection (selector project)
open GaussianNamedFiniteProductFamily (regularRows regular_at subst_regularRows)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open GaussianNamedLinearFactor (leftRows rightRows)
open GaussianNamedLinearForm (nameF data subst_data)
open GaussianNamedMatrixAction (matrix row column address inputs triple params cell entry entry_regular cell_at
  subst_matrix subst_inputs subst_params)
open GaussianNamedRectangle (flip flip_at outer outer_at rectangleF transpose_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recovers (g h : PR 2) (u v : PTm 2) (K N y z k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    crossEquivalent (nameF g h (flip u) v) constantF
      (data (Syn.shift K) (pairT (var 0) (Syn.shift y)) (Syn.shift z))
      (inst2 selector (var 0) (Syn.shift k)))

ipra_subst recovers [Syn.shift_subst,Syn.subst_shift,subst_crossEquivalent,subst_data]

def output (f g h : PR 2) (t u v : PTm 2) := nameF (nameF f g t u) h address v

private theorem along_row (f g h : PR 2) (t u v : PTm 2) (N K x y z i : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] regularRows h v K z) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] leftRows f g h (triple f g h) t u (cell f g h t u v) N x (pairT i y)
      (inst2 v i z) (pairT i (params x y z)) := by
  unfold leftRows
  ipra_enter [hj] with [hf,hg,hh,hi] using [subst_regularRows,subst_matrix,subst_params,
    subst_crossEquivalent,subst_multiplyData,subst_inst2,subst_pairT]
  ipra_scope j sh Δ shifting [N,K,x,y,z,i]
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) (cell_at f g h t u v j i' x' y' z').eqSymm
    (cross_refl _ _ (entry_regular f g h t u v N' K' x' y' z' j i' hf hg hh hj hi))

private theorem along_column (f g h : PR 2) (t u v : PTm 2) (N K x y z j : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] regularRows h v K z) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rightRows g h f (triple f g h) (flip u) v (flip (cell f g h t u v))
      K (pairT j y) z (inst2 t j x) (pairT j (params x y z)) := by
  unfold rightRows
  ipra_enter [hi] with [hf,hg,hh,hj] using [subst_regularRows,subst_matrix,subst_params,
    subst_crossEquivalent,subst_multiplyData,subst_inst2,subst_pairT]
  ipra_scope i sh Δ shifting [N,K,x,y,z,j]
  ipra_rw [flip_at u,flip_at (cell f g h t u v),cell_at] using [subst_crossEquivalent,subst_multiplyData]
  exact cross_refl _ _ (entry_regular f g h t u v N' K' x' y' z' j' i hf hg hh hj hi)

theorem expand (f g h : PR 2) (t u v : PTm 2) (N K x y z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] regularRows h v K z) :
    Γ ⊢[PRAAx] crossEquivalent (output f g h t u v) (rectangleF (triple f g h) (cell f g h t u v))
      (data K (inputs N x y) z) (GaussianNamedFiniteSumFamily.data K (pairT N (params x y z))) := by
  apply family_sum_cross (multiplyF h (nameF f g t u))
    (GaussianNamedFiniteSumFamily.nameF (triple f g h) (cell f g h t u v))
    (GaussianNamedLinearForm.address (nameF f g t u) h address v) outer K
    (pairT (inputs N x y) z) (pairT N (params x y z))
  unfold equalRows
  ipra_enter [hi] with [hf,hg,hh] using [subst_regularRows,subst_matrix,subst_params,subst_inputs,subst_pairT]
  ipra_scope i sh Δ shifting [N,K,x,y,z]
  ipra_rw [GaussianNamedLinearForm.address_at,GaussianNamedMatrixAction.address_at,outer_at]
    using [subst_crossEquivalent,subst_multiplyData]
  exact GaussianNamedLinearFactor.left f g h (triple f g h) t u (cell f g h t u v) N' x' (pairT i y')
    (inst2 v i z') (pairT i (params x' y' z')) hf (row _ _ _ _ _ _ hg hi) (regular_at _ _ _ _ _ hh hi)
    (along_row _ _ _ _ _ _ _ _ _ _ _ _ hf hg hh hi)

private theorem projection (f g h : PR 2) (t u v : PTm 2) (N K x y z k : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] regularRows h v K z) (inv : Γ ⊢[PRAAx] recovers g h u v K N y z k) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f constantF t selector)
      (rectangleF (triple f g h) (flip (cell f g h t u v)))
      (data N x k) (GaussianNamedFiniteSumFamily.data N (pairT K (params x y z))) := by
  apply family_sum_cross (multiplyF constantF f)
    (GaussianNamedFiniteSumFamily.nameF (triple f g h) (flip (cell f g h t u v)))
    (GaussianNamedLinearForm.address f constantF t selector) outer N (pairT x k) (pairT K (params x y z))
  unfold equalRows
  ipra_enter [hj] with [hf,hg,hh] using [subst_regularRows,subst_matrix,subst_params,subst_pairT]
  ipra_scope j sh Δ shifting [N,K,x,y,z]
  have e := Prf.impE inv.allOpen.wk hj
  have a := NameTactics.multiply_cross (cross_symm _ _ _ _ e) (cross_refl _ _ (regular_at _ _ _ _ _ hf hj))
  ipra_rw [GaussianNamedLinearForm.address_at,outer_at] using [subst_crossEquivalent]
  exact cross_trans _ _ _ _ _ _ a (GaussianNamedLinearFactor.right g h f (triple f g h) (flip u) v
    (flip (cell f g h t u v)) K' (pairT j y') z' (inst2 t j x') (pairT j (params x' y' z'))
    (column _ _ _ _ _ _ hg hj) hh (regular_at _ _ _ _ _ hf hj)
    (along_column _ _ _ _ _ _ _ _ _ _ _ _ hf hg hh hj))

/-- The measured linear form on the output recovers the original coordinate. -/
theorem recover (f g h : PR 2) (t u v : PTm 2) (N K x y z k : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] regularRows h v K z) (hk : Γ ⊢[PRAAx] lt k N)
    (inv : Γ ⊢[PRAAx] recovers g h u v K N y z k) :
    Γ ⊢[PRAAx] crossEquivalent f (output f g h t u v)
      (inst2 t k x) (data K (inputs N x y) z) := by
  have forward := transpose_right _ _ _ _ _ _ _ (expand f g h t u v N K x y z hf hg hh)
  have back := projection f g h t u v N K x y z k hf hg hh inv
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (project f t N x k hf hk))
    (cross_trans _ _ _ _ _ _ back (cross_symm _ _ _ _ forward))

#print axioms expand
#print axioms recover

end LeanProofs.IPRA.Analysis.GaussianNamedRowRecovery
