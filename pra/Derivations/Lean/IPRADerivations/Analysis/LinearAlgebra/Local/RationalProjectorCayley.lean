import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorPatch

/-! # Restricting a Cayley parameter to a projector

A projector modulo p suffices. Patching I+X and I−X gives the
two sides of the parameter X ⊗ S, with corrected local inverses. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalProjectorPatch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq wellFormedRect_matAdd subst_matAdd)
open RationalKroneckerProduct (matKron integralRect_matKron matKron_neg_left matKron_congr_matEq)
open RationalLocalCayley (regular)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub wellFormedRect_matSub subst_matSub)
open RationalMatrixValuation (modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X P Q S m h : PTm n}

def positiveInv (p X P S m h : PTm n) := patchInverse p (matAdd (identityMat m) X m m) P S m h
def negativeInv (p X Q S m h : PTm n) := patchInverse p (matSub (identityMat m) X m m) Q S m h

ipra_subst positiveInv [subst_patchInverse,subst_matAdd,subst_identityMat]
ipra_subst negativeInv [subst_patchInverse,subst_matSub,subst_identityMat]

theorem patch_sides (X S m h : PTm n) :
    let M := matKron X S m m h h
    let I := identityMat m
    let J := identityMat (m*h)
    let d := m*h
    Γ ⊢[PRAAx] matEq (patch (matAdd I X m m) S m h) (matAdd J M d d) d d ⋏
      matEq (patch (matSub I X m m) S m h) (matSub J M d d) d d := by
  intro M I J d
  have l : Γ ⊢[PRAAx] matEq (matSub (matAdd I X m m) I m m) X m m := by ipra_mat_expr
  have r : Γ ⊢[PRAAx] matEq (matSub (matSub I X m m) I m m) (matNeg X m m) m m := by ipra_mat_expr
  exact .andI (matAdd_congr_matEq (matEq_refl J d d) (matKron_congr_matEq l (matEq_refl S h h)))
    (matAdd_congr_matEq (matEq_refl J d d)
      (matEq_trans (matKron_congr_matEq r (matEq_refl S h h)) (matKron_neg_left _ _ _ _ _ _)))

theorem projector_regular (hp : Γ ⊢[PRAAx] prime p)
    (reg : Γ ⊢[PRAAx] regular p X P Q m)
    (is : Γ ⊢[PRAAx] integralRect p S h h)
    (sq : Γ ⊢[PRAAx] modAt p one (matMul S S h h h) S h h) :
    Γ ⊢[PRAAx] regular p (matKron X S m m h h)
      (positiveInv p X P S m h) (negativeInv p X Q S m h) (m*h) := by
  have e := patch_sides (Γ := Γ) X S m h
  refine .andI (integralRect_matKron _ _ _ _ _ _ _ hp reg.andE₁ is) (.andI ?_ ?_)
  · exact unimodular_congr _ _ _ _ _ _ hp (wellFormedRect_matAdd _ _ _ _)
      (wellFormedRect_matMul _ _ _ _ _) e.andE₁ (matEq_refl _ _ _)
      (patch_unimodular hp reg.andE₂.andE₁ is sq)
  · exact unimodular_congr _ _ _ _ _ _ hp (wellFormedRect_matSub _ _ _ _)
      (wellFormedRect_matMul _ _ _ _ _) e.andE₂ (matEq_refl _ _ _)
      (patch_unimodular hp reg.andE₂.andE₂ is sq)

#print axioms subst_positiveInv
#print axioms subst_negativeInv
#print axioms patch_sides
#print axioms projector_regular

end LeanProofs.IPRA.Analysis.RationalProjectorPatch
