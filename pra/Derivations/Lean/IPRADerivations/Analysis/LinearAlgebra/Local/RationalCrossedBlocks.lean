import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMovedBlocks

/-! # Block estimates for the reverse change of coordinates

After a move at each end of a transition the lower corners are
unchanged. Each diagonal block needed for the reverse parameter
loses only a digits, even when the whole matrix loses 2a. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement subst_complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress embed shear subst_shear)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a k m b c r t B C D U X V F G z : PTm n}

def crossPlus (A F H m : PTm n) :=
  matMul (matMul (shear A m) F m m m) (shear H m) m m m

def crossMinus (A F H m : PTm n) :=
  matMul (matMul (complement A m) F m m m) (complement H m) m m m

ipra_subst crossPlus [subst_matMul,subst_shear]
ipra_subst crossMinus [subst_matMul,subst_complement]

theorem crossed_blocks (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integralRect p z b r) (y : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (vx : Γ ⊢[PRAAx] matEq (matMul V X t m c) (zeroMat t c) t c)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D r m r) (identityMat r) r r)
    (gc : Γ ⊢[PRAAx] bound p (compress U X G m r c) r c (ZT.ofNat (a+k)))
    (fc : Γ ⊢[PRAAx] bound p (compress V B F m t b) t b (ZT.ofNat (a+k))) :
    let M := fractionalMove p a B U z m b r
    let N := fractionalMove p a X V y m c t
    let H := crossMinus M G N m
    let J := crossPlus N F M m
    Γ ⊢[PRAAx] modAt p k (compress C X H m b c) (compress C X G m b c) b c ⋏
      modAt p k (compress V D J m t r) (compress V D F m t r) t r ⋏
      matEq (compress U X H m r c) (compress U X G m r c) r c ⋏
      matEq (compress V B J m t b) (compress V B F m t b) t b := by
  intro M N H J
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · refine symmAt hp (of_equal hp ?_ (divide_power_bound hp (integral_left hp iz gc)))
    unfold H M N crossMinus fractionalMove complement compress embed
    ipra_mat_expr [vx,cb]
  · refine of_equal hp ?_ (divide_power_bound hp (integral_right hp fc iz))
    unfold J M N crossPlus fractionalMove shear compress embed
    ipra_mat_expr [vx,ud]
  · unfold H M N crossMinus fractionalMove complement compress embed
    ipra_mat_expr [ub,vx]
  · unfold J M N crossPlus fractionalMove shear compress embed
    ipra_mat_expr [ub,vx]

#print axioms crossed_blocks

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
