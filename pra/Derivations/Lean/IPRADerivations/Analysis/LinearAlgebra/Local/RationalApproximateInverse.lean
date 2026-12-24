import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Correcting an approximate inverse at a prime

If AP is the identity modulo p, multiply P on the right by an explicit
local inverse of AP. For square A this supplies a left inverse as well,
which can be composed with a row selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_comm)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalExceptional (pDivRect nearId_add_unimodular)
open RationalLocalInversion (localSmithInv subst_localSmithInv)
open RationalLocalModuleLength (peDivRect_integral)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel wellFormedRect_matSub)
open RationalPrimeSumFloor (subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B P S H M m r : PTm n}

def nearInverse (p B m : PTm n) :=
  localSmithInv p (matAdd (identityMat m) (matSub B (identityMat m) m m) m m) m

ipra_subst nearInverse [subst_localSmithInv,subst_matAdd,subst_identityMat,subst_matSub]

theorem near_inverse (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] modAt p one B (identityMat m) m m) :
    let U := nearInverse p B m
    Γ ⊢[PRAAx] integralRect p U m m ⋏ matEq (matMul B U m m m) (identityMat m) m m ⋏
      matEq (matMul U B m m m) (identityMat m) m m := by
  intro U
  let E := matSub B (identityMat m) m m
  have small : Γ ⊢[PRAAx] bound p E m m (ZT.ofNat one) := h
  have div : Γ ⊢[PRAAx] pDivRect p E m m := by
    refine .andI (peDivRect_integral hp (wellFormedRect_matSub _ _ _ _)
      (divide_integral hp small)) ?_
    ipra_enter [hi,hj] with [small] using [subst_bound,subst_atLeast,subst_cell]
    exact cell_bound small hi hj
  have unit := nearId_add_unimodular p E m hp div
  have eq := matEq_trans (matAdd_comm (Γ := Γ) (identityMat m) E m m)
    (matAdd_sub_cancel B (identityMat m) m m)
  exact .andI unit.andE₂.andE₁ (.andI
    (matEq_trans (matMul_congr_left U m m m (matEq_symm eq)) unit.andE₂.andE₂.andE₁)
    (matEq_trans (matMul_congr_right U m m m (matEq_symm eq)) unit.andE₂.andE₂.andE₂))

def correctedInverse (p A P m r : PTm n) :=
  matMul P (nearInverse p (matMul A P m r m) m) r m m

ipra_subst correctedInverse [subst_matMul,subst_nearInverse]

theorem corrected_right_inverse (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P r m)
    (h : Γ ⊢[PRAAx] modAt p one (matMul A P m r m) (identityMat m) m m) :
    let Z := correctedInverse p A P m r
    Γ ⊢[PRAAx] integralRect p Z r m ⋏ matEq (matMul A Z m r m) (identityMat m) m m := by
  intro Z
  have u := near_inverse hp h
  exact .andI (integralRect_matMul _ _ _ _ _ _ hp ip u.andE₁)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) u.andE₂.andE₁)

def rowRetraction (p S H P m M : PTm n) :=
  matMul (correctedInverse p (matMul S H m M m) P m m) S m m M

ipra_subst rowRetraction [subst_matMul,subst_correctedInverse]

theorem row_retraction (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] integralRect p S m M) (ip : Γ ⊢[PRAAx] integralRect p P m m)
    (h : Γ ⊢[PRAAx] modAt p one (matMul (matMul S H m M m) P m m m) (identityMat m) m m) :
    let R := rowRetraction p S H P m M
    Γ ⊢[PRAAx] integralRect p R m M ⋏ matEq (matMul R H m M m) (identityMat m) m m := by
  intro R
  have z := corrected_right_inverse hp ip h
  exact .andI (integralRect_matMul _ _ _ _ _ _ hp z.andE₁ hs)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (right_of_equal_width (.eqRefl m) z.andE₂))

#print axioms subst_nearInverse
#print axioms near_inverse
#print axioms subst_correctedInverse
#print axioms corrected_right_inverse
#print axioms subst_rowRetraction
#print axioms row_retraction

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
