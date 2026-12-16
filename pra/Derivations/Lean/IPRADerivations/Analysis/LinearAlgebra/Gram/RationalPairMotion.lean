import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairCross
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairIsometry

/-! # Reading the Hermitian pairing from an isometry

The first family is a scaled coordinate summand. Its inverse
image under an isometry gives the second family, with mixed
pairing determined by a single coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSelectedTests
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N u F Z W L : PTm n}

def motion (s : TracePair n) (H h N F Z W L : PTm n) :=
  let b := s.v*h
  matEq s.Y (hcatMat Z W b h h) b (two*h) ⋏
    matEq (metricGram H F b b) H b b ⋏
    matEq (matMul F W b b h) Z b h ⋏
    matEq (forms H Z b h) (matMul (scaleMat (natCode N) (s.trace h) h h) L h h b) h b ⋏
    matEq (matMul L Z h b h) (identityMat h) h h

theorem isometry_entries (s : TracePair n)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (coord : Γ ⊢[PRAAx] matEq (matMul L W h (s.v*h) h) (regRep s.E h u) h h) :
    Γ ⊢[PRAAx] s.entries h N u := by
  dsimp only [motion] at move
  ipra_rcases move as ⟨columns,iso,image,row,unit⟩
  have cross := pair_cross H columns
  have vals := pair_isometry iso image row unit coord
  have h₀ := Order.lt_succ_of_le (Γ := Γ) (zero_le one)
  have h₁ := Order.lt_succ_of_le (Γ := Γ) (le_refl one)
  exact .andI (s.pair_read reg h₀ h₀ (matEq_trans cross.andE₁ vals.andE₁))
    (.andI (s.pair_read reg h₀ h₁ (matEq_trans cross.andE₂.andE₁ vals.andE₂.andE₁))
      (s.pair_read reg h₁ h₁ (matEq_trans cross.andE₂.andE₂ vals.andE₂.andE₂)))

#print axioms isometry_entries

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
