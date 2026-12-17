import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProjectionResidue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenProjectionRows

/-! # One representative per output for the two diagonal index tests

The representative need only be an integral matrix in the prescribed
residue class. Its row congruence transfers independently to every
nonzero term carrying that residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockMatrices (subst_vcatMat)
open RationalBlockTriangular (subst_matAdd)
open RationalBorderScale (subst_border)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (subst_integerRect)
open RationalIntegralPlane (subst_negativeProjection)
open RationalLatticeBox (rectKey subst_rectKey)
open RationalMatrixAlgebra (subst_matEq subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X A L R T Y Z g t f N E a C M q p : PTm n}

def representative (L R T Y Z g t f N q p : PTm n) :=
  let h := two*f
  let d := (g+one+(t+t))*h
  let b : EntryCongruence n := ⟨T,Y,Z⟩
  integerMatrix L d ⋏ rectKey L d d (q*p) ≐ R ⋏
    b.check (projectionRows L N g t h d) d (h+f) f q

ipra_subst representative [subst_integerMatrix,subst_rectKey,EntryCongruence.check,
  subst_integerRect,subst_matEq,projectionRows,subst_vcatMat,subst_negativeProjection,
  subst_matMul,subst_matAdd,subst_border]

def certificate (L T Y Z X N g t f q p : PTm n) : EntryIndex n :=
  let b : EntryCongruence n := ⟨T,Y,Z⟩
  .rows (b.atMotion X L N g t (g+one+(t+t)) f q p)

theorem certificate_check (term : Γ ⊢[PRAAx] single X A R g t f N E a C M)
    (level : Γ ⊢[PRAAx] M ≐ q*p)
    (pos : Γ ⊢[PRAAx] le one (q*p))
    (rep : Γ ⊢[PRAAx] representative L R T Y Z g t f N q p) :
    let d := (g+one+(t+t))*(two*f)
    Γ ⊢[PRAAx] (certificate L T Y Z X N g t f q p).check
      (projectionRows X N g t (two*f) d) d f q := by
  intro d
  dsimp only [single] at term
  ipra_rcases term as ⟨rank,_,_,_,int,code,_⟩
  ipra_rw [level] at code using [subst_rectKey]
  exact EntryCongruence.at_motion ⟨T,Y,Z⟩ N rank (.eqRefl _) pos rep.andE₁ int
    (code.eqTrans rep.andE₂.andE₁.eqSymm) rep.andE₂.andE₂

#print axioms subst_representative
#print axioms certificate_check

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
