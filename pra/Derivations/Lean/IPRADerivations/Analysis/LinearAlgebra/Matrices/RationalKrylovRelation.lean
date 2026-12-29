import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovPause
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovInvariance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # A monic relation and its degree bound

The field retraction of a full prefix reads the coefficients of the
next column. Negating them gives a monic relation. Conversely, any
such relation gives a cutoff for the first-dependence search. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockRank (count_dimensions count_of_fixed invariant fixes_all scan subst_scan)
open RationalBlockTriangular
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image)
open RationalIndependentColumns (fixes_right_mul fixes_equal)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_neg_right matNeg_neg)
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)
open RationalOrthogonalBasis (matMul_zero_inner)
open RationalTensorPower (span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a T V C m h d s b : PTm n}

def sectionOf (T V m h s : PTm n) := fstT (scan (orbit T V (m*h) h s) m s h s)
def projection (T V m h s : PTm n) :=
  matMul (orbit T V (m*h) h s) (sectionOf T V m h s) (m*h) (s*h) (m*h)
def coeff (T V m h s : PTm n) :=
  matNeg (matMul (sectionOf T V m h s) (iterate T V (m*h) h s) (s*h) (m*h) h) (s*h) h
def relation (T V C b h s : PTm n) :=
  matEq (matAdd (iterate T V b h s) (matMul (orbit T V b h s) C b (s*h) h) b h) (zeroMat b h) b h

ipra_subst sectionOf [subst_scan,subst_orbit]
ipra_subst projection [subst_matMul,subst_orbit,subst_sectionOf]
ipra_subst coeff [subst_matNeg,subst_matMul,subst_sectionOf,subst_iterate]
ipra_subst relation [subst_matEq,subst_matAdd,subst_matMul,subst_orbit,subst_iterate,subst_zeroMat]

theorem fixes_of_span {P A X k r : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul P A b b k) A b k)
    (inc : Γ ⊢[PRAAx] matEq (matMul (span A b k) X b b r) X b r) :
    Γ ⊢[PRAAx] matEq (matMul P X b b r) X b r := by
  have fac := (image A k (Γ := Γ) (sym b) (pivots b)).andE₂.andE₁
  exact fixes_equal inc (fixes_right_mul X r (fixes_equal fac (fixes_right_mul _ b fix)))

theorem projection_fixes (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (cap : Γ ⊢[PRAAx] le (size T V m h (succ d)) d) :
    let s := degree T V m h d
    let Y := orbit T V (m*h) h (succ s)
    Γ ⊢[PRAAx] matEq (matMul (projection T V m h s) Y (m*h) (m*h) (succ s*h)) Y (m*h) (succ s*h) := by
  intro s Y
  have mem := orbit_block s (isRatField_comm field).andE₁ ht hv
  exact fixes_of_span (fixes_all (invariant field mem (le_refl s)).andE₂.andE₁)
    (degree_fixes hh field ht hv cap)

theorem coeff_block (s : PTm n) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) :
    Γ ⊢[PRAAx] isBlockAlgMat E a s one h (coeff T V m h s) := by
  have alg := (isRatField_comm field).andE₁
  have sec := (invariant field (orbit_block s alg ht hv) (le_refl s)).andE₁
  have c := isBlockAlgMat_neg (isBlockAlgMat_matMul alg sec (iterate_block s alg ht hv))
  ipra_rw [one_mul] at c using [subst_isBlockAlgMat,subst_matNeg,subst_matMul]
  exact c

theorem degree_relation (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (cap : Γ ⊢[PRAAx] le (size T V m h (succ d)) d) :
    let s := degree T V m h d
    Γ ⊢[PRAAx] relation T V (coeff T V m h s) (m*h) h s := by
  intro s
  let A := orbit T V (m*h) h s
  let L := sectionOf T V m h s
  let X := iterate T V (m*h) h s
  have fixed := (fixes_succ (projection_fixes hh field ht hv cap)).andE₂
  have e := matEq_trans (matEq_symm (matMul_assoc A L X (m*h) (s*h) (m*h) h)) fixed
  have lower := matEq_trans (matMul_neg_right A _ (m*h) (s*h) h) (matNeg_congr_matEq e)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl X _ _) lower) (matAdd_neg_cancel X _ _)

theorem relation_factor (rel : Γ ⊢[PRAAx] relation T V C b h s) :
    Γ ⊢[PRAAx] matEq (iterate T V b h s)
      (matMul (orbit T V b h s) (matNeg C (s*h) h) b (s*h) h) b h := by
  let X := matMul (orbit T V b h s) C b (s*h) h
  refine matEq_trans ?_ (matEq_symm (matMul_neg_right _ _ _ _ _))
  exact matEq_of_matSub_zero (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (matNeg_neg X b h)) rel)

theorem relation_pos (rel : Γ ⊢[PRAAx] relation T V C b h s)
    (live : Γ ⊢[PRAAx] neg (matEq V (zeroMat b h) b h)) :
    Γ ⊢[PRAAx] le one s := by
  ipra_rcases zero_or_succ s as z | pos with [rel,live]
  · have fac := relation_factor rel
    ipra_rw [z,zero_mul] at fac using [subst_matEq,subst_iterate,subst_matMul,subst_matNeg,subst_orbit]
    exact .botE _ (live.impE (ipra_chain matEq_trans
      [matEq_symm (iterate_zero T V b h),fac,matMul_zero_inner _ _ _ _]))
  exact Common.one_le_of_pos pos

theorem relation_cap (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (rel : Γ ⊢[PRAAx] relation T V C (m*h) h d) :
    Γ ⊢[PRAAx] le (size T V m h (succ d)) d := by
  let X := orbit T V (m*h) h d
  have mem := fun i => orbit_block i (isRatField_comm field).andE₁ ht hv
  have pre := (image X (d*h) (Γ := Γ) (sym (m*h)) (pivots _)).andE₂.andE₂
  have last := fixes_equal (matEq_symm (relation_factor rel)) (fixes_right_mul _ _ pre)
  exact le_trans (count_of_fixed hh field (mem d) (mem (succ d)) (fixes_append pre last))
    (count_dimensions hh field (mem d)).andE₂

#print axioms fixes_of_span
#print axioms projection_fixes
#print axioms coeff_block
#print axioms degree_relation
#print axioms relation_factor
#print axioms relation_pos
#print axioms relation_cap

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
