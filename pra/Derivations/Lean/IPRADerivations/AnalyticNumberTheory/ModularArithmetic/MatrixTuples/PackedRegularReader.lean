import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalCompression

/-! # Reading a regular algebra action in the residue ring

A normalized simultaneous eigenrow on a basis gives a quotient
of each integral block action. The entrywise evaluation of the
action is the reduction of the rational matrix H Z J, with H and
J obtained by tensoring a row and a column with the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 995000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (matMul subst_matMul integralRect)
open RationalSplitColumn (unitBasisEigenrow readRow subst_readRow inject subst_inject
  readRow_integral inject_integral readRow_inject project_section)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L m Z : PTm n}

def evaluationMap (p k m h L : PTm n) := localPack p k m (m*h) (readRow m h L)

def evaluationSection (p k m h u : PTm n) := localPack p k (m*h) m (inject m h u)

def evaluated (p k m h u L Z : PTm n) :=
  localPack p k m m (matMul (matMul (readRow m h L) Z m (m*h) (m*h)) (inject m h u) m (m*h) m)

ipra_subst evaluationMap [subst_localPack,subst_readRow]
ipra_subst evaluationSection [subst_localPack,subst_inject]
ipra_subst evaluated [subst_localPack,subst_matMul,subst_readRow,subst_inject]

theorem evaluation_section (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L) :
    Γ ⊢[PRAAx] mul (pw p k) m (m*h) m (evaluationMap p k m h L) (evaluationSection p k m h u) ≐
      unit (pw p k) m :=
  localPack_section hp hk (readRow_integral m hp row.andE₂.andE₁)
    (inject_integral m hp row.andE₁) (readRow_inject m hp row.andE₂.andE₂.andE₁)

theorem evaluation_stable (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z) :
    Γ ⊢[PRAAx] quotientStable (pw p k) m (m*h) (evaluationMap p k m h L)
      (evaluationSection p k m h u) (localPack p k (m*h) (m*h) Z) := by
  ipra_obtain ⟨iu,il,lu,eig⟩ := row
  exact localPack_quotientStable hp (readRow_integral m hp il) (inject_integral m hp iu) iz
    (project_section hp alg iu il lu iz mem eig)

theorem evaluated_eq (hp : Γ ⊢[PRAAx] prime p) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h)) :
    Γ ⊢[PRAAx] evaluated p k m h u L Z ≐ compression (pw p k) m (m*h)
      (evaluationMap p k m h L) (localPack p k (m*h) (m*h) Z) (evaluationSection p k m h u) :=
  localPack_compression k hp (readRow_integral m hp row.andE₂.andE₁)
    (inject_integral m hp row.andE₁) iz

#print axioms evaluation_section
#print axioms evaluation_stable
#print axioms evaluated_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
