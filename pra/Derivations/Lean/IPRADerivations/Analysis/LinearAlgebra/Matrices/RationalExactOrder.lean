import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrderStride

/-! # An exact order test covering all exponents

The quantifier is internal to the arithmetic theory. Taking a stride
therefore preserves a single order certificate even when the new order
is itself a variable. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N s U d : PTm n}

def exactOrder (U d P : PTm n) :=
  Fm.all (Fm.iff (matEq (power (Syn.shift U) (Syn.shift d) (var 0))
    (identityMat (Syn.shift d)) (Syn.shift d) (Syn.shift d)) (dvd (Syn.shift P) (var 0)))

ipra_subst exactOrder [Fm.iff,subst_matEq,subst_power,subst_identityMat,dvd,rem,subst_ap2,
  Syn.subst_shift,Syn.shift_subst]

theorem exactOrder_at (j : PTm n) (ord : Γ ⊢[PRAAx] exactOrder U d P) :
    Γ ⊢[PRAAx] Fm.iff (matEq (power U d j) (identityMat d) d d) (dvd P j) := by
  ipra_elim ord at j using [exactOrder,Fm.iff,subst_matEq,subst_power,subst_identityMat,
    dvd,rem,subst_ap2]

theorem exact_stride (hs : Γ ⊢[PRAAx] le one s) (level : Γ ⊢[PRAAx] P ≐ N*s)
    (ord : Γ ⊢[PRAAx] exactOrder U d P) :
    Γ ⊢[PRAAx] exactOrder (power U d s) d N := by
  unfold exactOrder
  ipra_enter [] with [hs,level,ord] using [subst_exactOrder,subst_power]
  exact order_stride hs level (exactOrder_at _ ord)

#print axioms subst_exactOrder
#print axioms exactOrder_at
#print axioms exact_stride

end LeanProofs.IPRA.Analysis.RationalCyclicAction
