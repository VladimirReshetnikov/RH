import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedLinearForm
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedRectangle
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Core.EvalTactics

/-! # Matrix action on a vector of regular Gaussian names

A matrix is addressed by a column index with the row packed into the
data. Each output is the linear form for that row. The same matrix
can also be read by columns, with no change of input precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedMatrixAction

open_ipra

open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData multiply_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at subst_regularRows)
open GaussianNamedLinearForm (nameF data subst_data)
open GaussianNamedRectangle (flip flip_at)
open NameTactics (pointCN_data_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (g : PR 2) (u : PTm 2) (K N y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ regularRows g u (Syn.shift N) (pairT (var 0) (Syn.shift y)))

def address : PTm 2 :=
  data (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

def inputs (N x y : PTm n) := pairT N (pairT x y)
ipra_subst matrix [Syn.shift_subst,Syn.subst_shift,subst_regularRows]
ipra_subst inputs

theorem row (g : PR 2) (u : PTm 2) (K N y i : PTm n)
    (h : Γ ⊢[PRAAx] matrix g u K N y) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] regularRows g u N (pairT i y) := by
  ipra_elim h at i with [hi] using [matrix,subst_regularRows]

theorem column (g : PR 2) (u : PTm 2) (K N y j : PTm n)
    (h : Γ ⊢[PRAAx] matrix g u K N y) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] regularRows g (flip u) K (pairT j y) := by
  ipra_enter [hi] with [h,hj] using [subst_matrix,subst_pairT]
  ipra_scope i sh Δ shifting [K,N,y,j]
  have r := row g u K' N' y' i h hi
  exact pointCN_data_congr (flip_at u j' i y').eqSymm (regular_at g u N' (pairT i y') j' r hj)

theorem address_at (i N x y : PTm n) :
    Γ ⊢[PRAAx] inst2 address i (inputs N x y) ≐ data N x (pairT i y) := by
  ipra_eval [address,inputs,subst_data]

theorem regular (f g : PR 2) (t u : PTm 2) (N K x y : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y) :
    Γ ⊢[PRAAx] regularRows (nameF f g t u) address K (inputs N x y) := by
  ipra_enter [hi] with [hf,hg] using [subst_regularRows,subst_matrix,subst_inputs]
  ipra_scope i sh Δ shifting [N,K,x,y]
  have r := row g u K' N' y' i hg hi
  exact pointCN_data_congr (address_at i N' x' y').eqSymm
    (GaussianNamedLinearForm.regular f g t u N' x' (pairT i y') hf r)

def triple (f g h : PR 2) := multiplyF (multiplyF h g) f

def entry (f g h : PR 2) (t u v : PTm 2) (j i x y z : PTm n) :=
  multiplyData (multiplyF h g) f
    (multiplyData h g (inst2 v i z) (inst2 u j (pairT i y))) (inst2 t j x)

def params (x y z : PTm n) := pairT x (pairT y z)

def cell (f g h : PR 2) (t u v : PTm 2) : PTm 2 :=
  let p := sndT (var 1)
  entry f g h t u v (var 0) (fstT (var 1)) (fstT p) (fstT (sndT p)) (sndT (sndT p))

ipra_subst entry [subst_multiplyData,subst_inst2]
ipra_subst params

theorem cell_at (f g h : PR 2) (t u v : PTm 2) (j i x y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (cell f g h t u v) j (pairT i (params x y z)) ≐ entry f g h t u v j i x y z := by
  let p := params x y z
  let a := pairT i p
  have xs := snd_pair (Γ := Γ) i p
  have hx := (congrFst xs).eqTrans (fst_pair x (pairT y z))
  have ys := (congrSnd xs).eqTrans (snd_pair x (pairT y z))
  have hy := (congrFst ys).eqTrans (fst_pair y z)
  have hz := (congrSnd ys).eqTrans (snd_pair y z)
  change Γ ⊢[PRAAx] Syn.subst ![j,a] (cell f g h t u v) ≐ _
  simp only [cell,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (entry f g h t u v (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [Prf.eqRefl j,fst_pair i p,hx,hy,hz] using [subst_entry]

theorem entry_regular (f g h : PR 2) (t u v : PTm 2) (N K x y z j i : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] regularRows h v K z) (hj : Γ ⊢[PRAAx] lt j N) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] pointCN (triple f g h) (entry f g h t u v j i x y z) :=
  multiply_fast (multiplyF h g) f _ _ (multiply_fast h g _ _ (regular_at _ _ _ _ _ hh hi)
    (regular_at g u N (pairT i y) j (row g u K N y i hg hi) hj)) (regular_at _ _ _ _ _ hf hj)

#print axioms row
#print axioms column
#print axioms address_at
#print axioms regular
#print axioms cell_at
#print axioms entry_regular

end LeanProofs.IPRA.Analysis.GaussianNamedMatrixAction
