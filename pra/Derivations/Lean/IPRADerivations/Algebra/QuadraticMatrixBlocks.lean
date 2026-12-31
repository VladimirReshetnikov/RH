import IPRADerivations.Algebra.QuadraticMatrixProduct

/-! # Reading a column of a quadratic matrix product in blocks

The local parameter p selects the left factor. The right factor
is common to all p. Each output row reads R consecutive entries
from a chosen column of the product. -/

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (args subst_args liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockArgs (a b : ZT n) (R N j z w : PTm n) :=
  args a b (pairT R (pairT N (pairT j (pairT z w))))

theorem shift_blockArgs (a b : ZT n) (R N j z w : PTm n) :
    Syn.shift (blockArgs a b R N j z w) =
      blockArgs (liftZ a) (liftZ b) (Syn.shift R) (Syn.shift N) (Syn.shift j)
        (Syn.shift z) (Syn.shift w) := by
  simp only [Syn.shift,blockArgs,liftZ,subst_args,subst_pairT]

private def blockBody (F V : QBody) : QT 12 :=
  let q := mulArgs ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ (var 8) (pairT (var 2) (var 10)) (var 11)
  (F.mul V).cell (var 1*var 7+var 0) (var 9) q

def blocks (F V : QBody) := bundle (k := 10) (blockBody F V)

theorem blocks_at (F V : QBody) (a b : ZT n) (R N j z w p i k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((blocks F V).cell i k (pairT p (blockArgs a b R N j z w)))
      (product F V a b N (i*R+k) j (pairT p z) w) := by
  have h := bundle_at (Γ := Γ) (blockBody F V) k ![i,p,a.pos,a.neg,b.pos,b.neg,R,N,j,z,w]
  simp only [blockBody,cell,val,mulArgs,subst_args,PTm.subst_mul,PTm.subst_add,
    subst_pairT,ZB.subst_val] at h
  apply QT.derive a b
  exact (QT.toQ_eq a b h).trans (QT.toQ_eq a b (F.mul_at V a b N (i*R+k) j (pairT p z) w))

#print axioms shift_blockArgs
#print axioms blocks_at

end LeanProofs.IPRA.QBody
