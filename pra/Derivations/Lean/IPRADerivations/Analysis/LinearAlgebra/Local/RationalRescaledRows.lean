import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMemberIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitSublattice

/-! # Rows in the zero coset at the rescaled threshold

The sum used in the discrepancy estimate already enumerates the
accepted lattice members. At the integer root radius we need no
additional input giving a sufficient box size. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnSearch (radix)
open RationalGaugeMinimum (balanceBound)
open LeanProofs.IPRA.Foundations.IntegerRoot (root)
open RationalBlockTriangular (zeroMat)

variable {Γ : List (Fm PTm 1)} {E e d D C X A R v j k : PTm 1}

def rowRadius {n : ℕ} (d C v : PTm n) := C * succ (root v d)

ipra_subst rowRadius [LeanProofs.IPRA.Foundations.IntegerRoot.subst_root]

def rowLimit {n : ℕ} (d C v A : PTm n) := pw (radix (rowRadius d C v) * weight A d) d

ipra_subst rowLimit [RationalColumnSearch.subst_radix,
  subst_rowRadius,RationalIntegralAdjugate.subst_weight]

def rowValue {n : ℕ} (d C v A k : PTm n) := memberPoint d (weight A d) (rowRadius d C v) k

ipra_subst rowValue [subst_memberPoint,RationalIntegralAdjugate.subst_weight,subst_rowRadius]

def memberRows (E e d D C v A : PTm 1) :=
  memberGrid E e d D C (weight A d*v) A (rowRadius d C v)

theorem rescaled_rows (E e d D C v A : PTm 1) :
    rescaledCount E e d D C v A (zeroMat d one) =
      ap2 (sumF (memberRows E e d D C v A)) (rowLimit d C v A) (var 0) := rfl

theorem row_spec (base : Γ ⊢[PRAAx] integerBasis E d) (hd : Γ ⊢[PRAAx] le one d)
    (hit : Γ ⊢[PRAAx] inst2 (memberRows E e d D C v A) k (var 0) ≐ one) :
    let Y := rowValue d C v A k
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem A d Y ⋏ selected E e d D C Y ⋏
      le (norm E d Y) (weight A d*v) ⋏ neg (vecZero Y d) := by
  have both := (memberGrid_iff E e d D C (weight A d*v) A (rowRadius d C v) k).iffMp hit
  have iy := memberPoint_integer (Γ := Γ) d (weight A d) (rowRadius d C v) k
  exact .andI iy (.andI both.andE₂ (orbitBit_spec base iy hd both.andE₁))

theorem row_size (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hit : Γ ⊢[PRAAx] inst2 (memberRows E e d D C v A) k (var 0) ≐ one)
    (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d (rowValue d C v A k)) d d) :
    let s := relativeSize E A d (rowValue d C v A k)
    Γ ⊢[PRAAx] le one s ⋏ le s v := by
  ipra_rcases row_spec base hd hit as ⟨iy,_,_,bound,live⟩
  exact .andI (relative_positive base ia nz iy ir factor (norm_nonzero field live))
    ((relative_cutoff v base ia nz iy ir factor).iffMpr bound)

theorem row_index (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d)
    (h : Γ ⊢[PRAAx] le (relativeSize E A d X) v) :
    let C := balanceBound d D e
    let j := memberIndex E e d D A (rowRadius d C v) X
    let Y := rowValue d C v A j
    Γ ⊢[PRAAx] lt j (rowLimit d C v A) ⋏
      (inst2 (memberRows E e d D C v A) j (var 0) ≐ one) ⋏
      samePrincipal E d X Y ⋏ (relativeSize E A d Y ≐ relativeSize E A d X) :=
  member_index_spec field base ie cap hd ia nz ix live ir factor h
    (LatticeCount.scaled_cutoff v nz hd)
    (scaled_radius (balanceBound d D e) (succ (root v d)) (weight A d))

theorem row_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hj : Γ ⊢[PRAAx] lt j (rowLimit d C v A)) (hk : Γ ⊢[PRAAx] lt k (rowLimit d C v A))
    (left : Γ ⊢[PRAAx] inst2 (memberRows E e d D C v A) j (var 0) ≐ one)
    (right : Γ ⊢[PRAAx] inst2 (memberRows E e d D C v A) k (var 0) ≐ one)
    (same : Γ ⊢[PRAAx] samePrincipal E d (rowValue d C v A j) (rowValue d C v A k)) :
    Γ ⊢[PRAAx] j ≐ k :=
  member_index_unique field base ie cap hd nz hj hk left right same

#print axioms subst_rowRadius
#print axioms subst_rowLimit
#print axioms subst_rowValue
#print axioms rescaled_rows
#print axioms row_spec
#print axioms row_size
#print axioms row_index
#print axioms row_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
