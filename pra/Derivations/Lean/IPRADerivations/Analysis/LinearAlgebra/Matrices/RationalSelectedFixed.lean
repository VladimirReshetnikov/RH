import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Foundations.FiniteLargestFiber

/-! # Summing a fiber of matrices that fix a common matrix

The selected sum acts on the fixed matrix by the size of the fiber.
No condition is imposed on the other summands or on the fiber size. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Foundations.FiniteLargestFiber
  (count subst_count count_at classBody class_body_at)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_zero_right matMul_zero_left matAdd_congr_matEq)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNaturalScaling (scale_zero scale_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t A : PTm 2} {N d z y j W i : PTm n}

def selectedFixed (t A : PTm 2) (N d z y j W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 t (var 0) (Syn.shift z) ≐ Syn.shift j) ⟶
    matEq (matMul (inst2 A (var 0) (Syn.shift y)) (Syn.shift W)
      (Syn.shift d) (Syn.shift d) (Syn.shift d)) (Syn.shift W) (Syn.shift d) (Syn.shift d))

ipra_subst selectedFixed [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matEq,subst_matMul]

theorem selectedFixed.atIndex (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W)
    (hi : Γ ⊢[PRAAx] lt i N) (hit : Γ ⊢[PRAAx] inst2 t i z ≐ j) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 A i y) W d d d) W d d := by
  ipra_elim h at i with [hi,hit] using [selectedFixed,subst_inst2,subst_matEq,subst_matMul]

private theorem count_next (t : PTm 2) (i z j : PTm n) :
    Γ ⊢[PRAAx] count t (succ i) z j ≐ count t i z j + eqb (inst2 t i z) j :=
  ipra_chain [count_at t (succ i) z j, sum_succ (classBody t) i (pairT j z),
    congrAdd (count_at t i z j).eqSymm (class_body_at t i j z)]

private theorem add_selected (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat (natCode (count t i z j)) W d d)
      (matMul (inst2 (kept t A) i (arguments j d z y)) W d d d) d d)
      (scaleMat (natCode (count t (succ i) z j)) W d d) d d := by
  ipra_cases (eq_or_ne (inst2 t i z) j) as [hit,miss] with [h,hi]
  · have step := ipra_chain [count_next t i z j, congrAdd (.eqRefl _) (eqb_of_eq hit),
      ← succ_eq_add_one (count t i z j)]
    ipra_rw [step,kept_hit A d y hit] using [subst_matEq,subst_matAdd,subst_matMul,
      subst_scaleMat,subst_natCode]
    exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (selectedFixed.atIndex h hi hit))
      (scale_succ _ _ _ _)
  · have step := ipra_chain [count_next t i z j, congrAdd (.eqRefl _) (eqb_of_ne miss),
      add_zero (count t i z j)]
    ipra_rw [step,kept_miss A d y miss] using [subst_matEq,subst_matAdd,subst_matMul,
      subst_scaleMat,subst_natCode]
    exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_left _ _ _ _))
      (matAdd_zero_right _ _ _)

theorem selectedFixed.sum (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W) :
    Γ ⊢[PRAAx] matEq (matMul (matSum (kept t A) N (arguments j d z y) d) W d d d)
      (scaleMat (natCode (count t N z j)) W d d) d d := by
  ipra_binduct_upto N using [subst_matEq,subst_matMul,subst_matSum,subst_arguments,
    subst_scaleMat,subst_natCode,subst_count]
  · have empty := (count_at (Γ := Γ) t zero z j).eqTrans (sum_zero (classBody t) (pairT j z))
    ipra_rw [empty] using [subst_matEq,subst_scaleMat,subst_natCode]
    exact ipra_chain matEq_trans [matMul_congr_left W d d d (matSum_zero _ _ _),
      matMul_zero_left d d d W, matEq_symm (scale_zero W d d)]
  · ipra_step [ih,hi] with [h] using [subst_selectedFixed,subst_matEq,subst_matMul,
      subst_matSum,subst_arguments,subst_scaleMat,subst_natCode,subst_count]
    exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (matSum_succ _ _ _ _),
      matMul_add_left _ _ _ _ _ _, matAdd_congr_matEq ih (matEq_refl _ _ _), add_selected h hi]

#print axioms selectedFixed.atIndex
#print axioms selectedFixed.sum

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
