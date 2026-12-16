import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Support conditions for padded columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m r p k : PTm n}

def tailZero (A m r p : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ le (Syn.shift p) (var 0) ⟶
    matEq (colVec (Syn.shift A) (Syn.shift m) (var 0)) (zeroMat (Syn.shift m) one) (Syn.shift m) one)

def agreeTop (Y J p N : PTm n) := matEq Y J p N

ipra_subst tailZero [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_colVec,subst_zeroMat]
ipra_subst agreeTop [subst_matEq]

theorem tail_at (tail : Γ ⊢[PRAAx] tailZero A m r p)
    (hk : Γ ⊢[PRAAx] lt k r) (hp : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] matEq (colVec A m k) (zeroMat m one) m one := by
  ipra_elim tail at k with [hk,hp] using [tailZero,subst_matEq,subst_colVec,subst_zeroMat]

#print axioms tail_at

end LeanProofs.IPRA.Analysis.RationalSplitColumn
