import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction

/-! # Commuting block shifts

Uniqueness of quotient and remainder identifies both the final block
and the total exponent of B. Testing on the columns of all the block
inclusions then gives commutation of the full matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalBlockShift

open_ipra
open RationalCyclicAction (commutes subst_commutes)
open RationalFirstBlock (block subst_block block_standard)
open RationalKroneckerProduct (kron_quo_lt)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F X Y B N h d s t u i : PTm n}

theorem swap_block (hN : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] lt u N)
    (e : Γ ⊢[PRAAx] shifts E X B N h d s) (f : Γ ⊢[PRAAx] shifts F Y B N h d t)
    (xy : Γ ⊢[PRAAx] commutes X Y h) (xb : Γ ⊢[PRAAx] commutes X B h)
    (yb : Γ ⊢[PRAAx] commutes Y B h) :
    Γ ⊢[PRAAx] matEq (matMul (matMul E F d d d) (block N h u) d d h)
      (matMul (matMul F E d d d) (block N h u) d d h) d h := by
  have qr := Order.double_carry s t u hN
  refine matEq_trans (two_steps hN hu e f) (matEq_trans ?_ (matEq_symm (two_steps hN hu f e)))
  ipra_rw [qr.andE₂] using [subst_matEq,subst_matMul,subst_block]
  exact matMul_congr_right _ _ _ _ (RationalBlockCarry.swap xy xb yb qr.andE₁)

theorem standard (dim : Γ ⊢[PRAAx] d ≐ N*h) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (matMul (block N h (quo i h)) (stdCol h (rem i h)) d h one)
      (stdCol d i) d one := by
  have qr := div_mod_at (x := i) (Common.pos_of_one_le hh)
  have act := block_standard (kron_quo_lt (lt_congr (.eqRefl _) dim hi)) dim qr.andE₂
  have back := (congrAdd (mul_comm (quo i h) h) (.eqRefl (rem i h))).eqTrans qr.andE₁.eqSymm
  ipra_rw [back] at act using [subst_matEq,subst_stdCol]
  exact act

theorem commute (dim : Γ ⊢[PRAAx] d ≐ N*h) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (e : Γ ⊢[PRAAx] shifts E X B N h d s)
    (f : Γ ⊢[PRAAx] shifts F Y B N h d t)
    (xy : Γ ⊢[PRAAx] commutes X Y h) (xb : Γ ⊢[PRAAx] commutes X B h)
    (yb : Γ ⊢[PRAAx] commutes Y B h) :
    Γ ⊢[PRAAx] commutes E F d := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [dim,hN,hh,e,f,xy,xb,yb] using
    [subst_matEq,subst_matMul,subst_stdCol,subst_shifts,subst_commutes]
  have col := standard dim hh hi
  have sw := swap_block hN (kron_quo_lt (lt_congr (.eqRefl _) dim hi)) e f xy xb yb
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm col))
    (matEq_trans ?_ (matMul_congr_right _ _ _ _ col))
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ sw) (matMul_assoc _ _ _ _ _ _ _))

#print axioms swap_block
#print axioms standard
#print axioms commute

end LeanProofs.IPRA.Analysis.RationalBlockShift
