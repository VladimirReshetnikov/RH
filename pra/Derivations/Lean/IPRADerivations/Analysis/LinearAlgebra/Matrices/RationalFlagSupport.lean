import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixCollision

/-! # Shorten a common family when one set of coefficients ends early

Suppose a nonzero leading coefficient on the left always requires
one on the right. When the right side uses only the first j columns,
one can drop all later blocks on the left, one at a time. The induction
uses fixed coefficient matrices throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra
open private drop_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixCollision
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V C d j h m k t : PTm n}

def supportedAt (A B d j h m : PTm n) :=
  Fm.all (let Z := zeroMat (Syn.shift h) (Syn.shift m)
          occurs (Syn.shift A) (Syn.shift B) (var 0) Z (Syn.shift d) (Syn.shift j)
            (Syn.shift h) (Syn.shift m) ⟶ matEq (var 0) Z (Syn.shift h) (Syn.shift m))

ipra_subst supportedAt [Syn.shift_subst,Syn.subst_shift,subst_zeroMat,subst_occurs,subst_matEq]

def supported (A B d j h t m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    supportedAt (Syn.shift A) (Syn.shift B) (Syn.shift d) (Syn.shift j + var 0 * Syn.shift h)
      (Syn.shift h) (Syn.shift m))

ipra_subst supported [Syn.shift_subst,Syn.subst_shift,subst_supportedAt]

theorem supported_at (rows : Γ ⊢[PRAAx] supported A B d j h t m)
    (early : Γ ⊢[PRAAx] lt k t) :
    Γ ⊢[PRAAx] supportedAt A B d (j+k*h) h m := by
  ipra_elim rows at k with [early] using [supported,subst_supportedAt]

theorem supported_zero (row : Γ ⊢[PRAAx] supportedAt A B d j h m)
    (ok : Γ ⊢[PRAAx] occurs A B C (zeroMat h m) d j h m) :
    Γ ⊢[PRAAx] matEq C (zeroMat h m) h m := by
  ipra_elim row at C with [ok] using [supportedAt,subst_zeroMat,subst_occurs,subst_matEq]

private theorem shorten (row : Γ ⊢[PRAAx] supportedAt A B d (j+k) h m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A U d (j+k+h) m) (matMul B V d j m) d m) :
    Γ ⊢[PRAAx] matEq (matMul A U d (j+k) m) (matMul B V d j m) d m := by
  let w := j+k
  let R := vcatMat V (zeroMat k m) j k m
  have pad := matEq_trans (drop_zero (Γ := Γ) (d := d) (j := w) (h := h) B R (matEq_refl _ _ _))
    (drop_zero (j := j) (h := k) B V (matEq_refl _ _ _))
  have part := matMul_congr_right A d (w+h) m (matEq_vcat_subMat (Γ := Γ) U w h m)
  have both := matEq_trans (matEq_symm part) (matEq_trans eq (matEq_symm pad))
  have nil := supported_zero row (occurs_of_columns both)
  have front := matMul_congr_right A d w m (matEq_subMat_zero_id (Γ := Γ) U w m)
  exact matEq_trans (matEq_symm front) (matEq_trans (matEq_symm (drop_zero A _ nil))
    (matEq_trans (matEq_symm part) eq))

theorem shorten_all (rows : Γ ⊢[PRAAx] supported A B d j h t m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A U d (j+t*h) m) (matMul B V d j m) d m) :
    Γ ⊢[PRAAx] matEq (matMul A U d j m) (matMul B V d j m) d m := by
  suffices all : Γ ⊢[PRAAx] (matEq (matMul A U d (j+t*h) m) (matMul B V d j m) d m ⟶
      matEq (matMul A U d j m) (matMul B V d j m) d m) from all.impE eq
  ipra_binduct_upto t using [subst_matEq,subst_matMul]
  · ipra_rw [zero_mul h,add_zero j] using [subst_matEq,subst_matMul]
    exact .impI Prf.hyp0
  · ipra_step [ih,hi] with [rows] using [subst_supported,subst_matEq,subst_matMul]
    ipra_scope i sh Δ shifting [j,h]
    have w : Δ ⊢[PRAAx] j'+succ i*h' ≐ j'+i*h'+h' := by ipra_ring
    ipra_rw [w] using [subst_matEq,subst_matMul]
    have row := supported_at rows hi
    exact .impI (ih.wk.impE (shorten row.wk Prf.hyp0))

#print axioms supported_at
#print axioms supported_zero
#print axioms shorten_all

end LeanProofs.IPRA.Analysis.RationalTailSystem
