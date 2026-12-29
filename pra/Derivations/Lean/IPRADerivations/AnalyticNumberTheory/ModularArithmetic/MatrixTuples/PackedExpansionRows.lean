import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedFamily
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceTail

/-! # Supplying all row tests for a local expansion

Require an integral right inverse only for the retained prefix.
Every later reading is automatically a well-formed matrix because
evaluation is a matrix product, even for an arbitrary input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 25100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalMatrixAlgebra
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow rationalEvaluation
  subst_rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2} {p s E m h u R L x i A : PTm n}

def hasIntegralSection (p A b : PTm n) :=
  let d := Syn.shift b
  Fm.ex (integralRect (Syn.shift p) (var 0) d d ⋏
    matEq (matMul (Syn.shift A) (var 0) d d d) (identityMat d) d d)

def sectionPrefix (G : PTm 2) (p b L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    hasIntegralSection (Syn.shift p) (inst2 G (var 0) (Syn.shift x)) (Syn.shift b))

ipra_subst hasIntegralSection [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_matEq,
  subst_matMul,subst_identityMat]
ipra_subst sectionPrefix [Syn.shift_subst,Syn.subst_shift,subst_hasIntegralSection,subst_inst2]

theorem sectionPrefix.atIndex {b : PTm n} (h : Γ ⊢[PRAAx] sectionPrefix G p b L x)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] hasIntegralSection p (inst2 G i x) b := by
  ipra_elim h at i with [hi] using [sectionPrefix,subst_hasIntegralSection,subst_inst2]

theorem hasIntegralSection.frame (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (inv : Γ ⊢[PRAAx] hasIntegralSection p A (m*h)) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (rationalEvaluation m h u R A)) ≐ one := by
  dsimp only [hasIntegralSection] at inv
  ipra_obtain ⟨ib,ab⟩ := inv with [hp,hs,field,row,ia,ma] using [Fermat.subst_prime,
    subst_isRatField,subst_unitBasisEigenrow,subst_integralRect,subst_isBlockAlgMat,
    subst_matEq,subst_matMul,subst_identityMat,subst_frameTest,subst_localPack,subst_rationalEvaluation]
  exact frameTest_of_evaluated_section hp hs field.andE₁ row ia ib ma ab

theorem resolvedFamily.expansionRows (a N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (inv : Γ ⊢[PRAAx] sectionPrefix G p (m*h) L x) :
    Γ ⊢[PRAAx] expansionRows (localFamily G) p m L N (readingContext p a m h u R x) := by
  unfold PackedRectangle.expansionRows
  ipra_enter [_hi] with [hp,hs,field,row,fam,inv] using [Fermat.subst_prime,
    subst_isRatField,subst_unitBasisEigenrow,subst_resolvedFamily,subst_sectionPrefix,
    subst_frameTest,subst_localPack,subst_wellFormedRect,subst_inst2,subst_readingContext]
  ipra_rw [localFamily_at] using [subst_frameTest,subst_localPack,subst_wellFormedRect]
  refine .andI ?_ (.impI (wellFormedRect_matMul _ _ _ _ _))
  ipra_enter [low] with [hp,hs,field,row,fam,inv]
  ipra_obtain ⟨ia,ma,_⟩ := resolvedFamily.row fam low
  exact hasIntegralSection.frame hp hs field row ia ma (sectionPrefix.atIndex inv low)

#print axioms sectionPrefix.atIndex
#print axioms hasIntegralSection.frame
#print axioms resolvedFamily.expansionRows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
