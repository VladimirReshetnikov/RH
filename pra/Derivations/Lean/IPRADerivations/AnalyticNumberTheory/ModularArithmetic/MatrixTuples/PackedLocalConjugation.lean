import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalUnits

/-! # Integral changes of basis on finite matrix codes

An integral matrix and its integral inverse give a permutation by
conjugation at each positive precision. The code of a conjugated
matrix is read by multiplication in the finite ring. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m G H A L : PTm n}

theorem localPack_basisChange (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (g : Γ ⊢[PRAAx] unimodular p G H m) :
    Γ ⊢[PRAAx] basisChange (pw p k) m (localPack p k m m G) (localPack p k m m H) :=
  .andI (localPack_lt k m m G hp) (.andI (localPack_lt k m m H hp)
    (localPack_right_inverse hp hk (unimodular_symm _ _ _ _ g)))

theorem localPack_conjugate (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (il : Γ ⊢[PRAAx] integralRect p L m m)
    (e : Γ ⊢[PRAAx] matEq L (matMul (matMul G A m m m) H m m m) m m) :
    Γ ⊢[PRAAx] localPack p k m m L ≐ conjugate (pw p k) m
      (localPack p k m m G) (localPack p k m m H) (localPack p k m m A) := by
  have i := integralRect_matMul _ _ _ _ _ _ hp ig ia
  exact ipra_chain [localPack_congr k hp il (integralRect_matMul _ _ _ _ _ _ hp i ih) e,
    localPack_mul k hp i ih,mul_eq _ _ _ _ (localPack_mul k hp ig ia) (.eqRefl _)]

theorem localPack_unconjugate (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (g : Γ ⊢[PRAAx] unimodular p G H m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (il : Γ ⊢[PRAAx] integralRect p L m m)
    (e : Γ ⊢[PRAAx] matEq L (matMul (matMul G A m m m) H m m m) m m) :
    Γ ⊢[PRAAx] conjugate (pw p k) m (localPack p k m m H) (localPack p k m m G)
      (localPack p k m m L) ≐ localPack p k m m A := by
  have inv := (localPack_basisChange hp hk g).andE₂.andE₂
  ipra_rw [localPack_conjugate k hp g.andE₁ g.andE₂.andE₁ ia il e] using [subst_conjugate]
  exact conjugate_inverse (le_trans hp.andE₁ (le_base_pw hk)) inv (localPack_lt k m m A hp)

#print axioms localPack_basisChange
#print axioms localPack_conjugate
#print axioms localPack_unconjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
