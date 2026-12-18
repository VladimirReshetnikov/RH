import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainVolume

/-! # Single-step volumes in varying starting metrics

For each lift, the initial determinant is removed before the individual
volumes are multiplied. The same starting determinant restores the raw
Gram determinant needed for the local comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide divide_of_product rationalEq_of_eq rationalEq_recode
  rationalEq_symm rationalEq_trans multiply_divide_cancel)
open RationalLiftChainExchange (detBody inst2_detBody)
open RationalLiftChainExchange renaming inst1 → dimAt, subst_inst1 → subst_dimAt
open RationalLocalInversion (scaleMat subst_scaleMat determinant_scaleMat)
open RationalMatrixAlgebra (matMul subst_matMul matEq subst_matEq)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular subst_regular regular_at)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {A R G B D : PTm 2} {d : PTm 1} {q N x i : PTm n}

def relativeBody (G B : PTm 2) (d : PTm 1) := divide (detBody G d) (detBody B d)

theorem inst2_relativeBody (G B : PTm 2) (d : PTm 1) (i x : PTm n) :
    inst2 (relativeBody G B d) i x =
      divide (determinant (inst2 G i x) (dimAt d x)) (determinant (inst2 B i x) (dimAt d x)) := by
  rw [← inst2_detBody,← inst2_detBody]
  exact subst_divide _ _ _

theorem restore_factor (a : PTm n) {b : PTm n} (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] rationalEq a (multiply (divide a b) b) :=
  rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel a b hb))
    (rationalEq_recode a))

theorem relative_factor (G : PTm 2) (hb : Γ ⊢[PRAAx] regular (detBody B d) N x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (determinant (inst2 G i x) (dimAt d x))
      (multiply (inst2 (relativeBody G B d) i x) (inst2 (detBody B d) i x)) := by
  rw [inst2_relativeBody,← inst2_detBody B]
  exact restore_factor _ (regular_at hb hi)

def normalizedEntries (A R G B : PTm 2) (d : PTm 1) (q N x : PTm n) :=
  let k := dimAt d (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 G (var 0) (Syn.shift x))
      (matMul (inst2 B (var 0) (Syn.shift x))
        (scaleMat (multiply (inst2 A (var 0) (Syn.shift x)) (Syn.shift q))
          (inst2 R (var 0) (Syn.shift x)) k k) k k k) k k)

ipra_subst normalizedEntries [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_matMul,
  subst_scaleMat,subst_multiply,subst_dimAt,subst_inst2]

theorem individual_of_factorizations (hb : Γ ⊢[PRAAx] regular (detBody B d) N x)
    (h : Γ ⊢[PRAAx] normalizedEntries A R G B d q N x)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (determinant (inst2 G (var 0) (Syn.shift x)) (dimAt d (Syn.shift x)))
        (multiply (inst2 D (var 0) (Syn.shift x)) (inst2 (detBody B d) (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] individual A R D d q N x := by
  apply individual_of_entries
  ipra_enter [hi]
  have nz := hb.allOpen.wk.impE hi
  have v := divide_of_product nz (e.allOpen.wk.impE hi)
  rw [inst2_detBody] at nz v
  exact rationalEq_trans (rationalEq_symm v)
    (rationalEq_trans (normalized_determinant nz (h.allOpen.wk.impE hi)) (determinant_scaleMat _ _ _))

theorem individual_of_normalized (hb : Γ ⊢[PRAAx] regular (detBody B d) N x)
    (h : Γ ⊢[PRAAx] normalizedEntries A R G B d q N x) :
    Γ ⊢[PRAAx] individual A R (relativeBody G B d) d q N x := by
  apply individual_of_factorizations hb h
  ipra_enter [hi] with [hb] using [subst_regular]
  exact relative_factor G hb hi

#print axioms inst2_relativeBody
#print axioms restore_factor
#print axioms relative_factor
#print axioms individual_of_factorizations
#print axioms individual_of_normalized

end LeanProofs.IPRA.Analysis.RationalChainVolume
