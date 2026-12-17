import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualTermRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedFactors

/-! # The index of a factor of the integral test entries on the diagonal

Positivity of the normalized term forces full width. Thus the chosen
minor retains the determinant of an integral left factor, regardless
of which rows were selected in the certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalExceptionalImage (full_lower_rect)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_refl matMul)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

structure EntryFactor (n : ℕ) where
  matrix : PTm n
  coordinates : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U J O j t τ T M N f c d z : PTm n} {a : EntryFactor n}

def EntryFactor.check (a : EntryFactor n) (x : Side n) (e z : PTm n) :=
  integerMatrix a.matrix e ⋏ integerRect a.coordinates e x.cut.q ⋏
    matEq x.entries (matMul a.matrix a.coordinates e e x.cut.q) e x.cut.q ⋏
    le z (magnitude (determinant a.matrix e))

theorem TracePair.minor_of_factor (s : TracePair n) (x : Side n)
    (hf : Γ ⊢[PRAAx] le one f) (hc : Γ ⊢[PRAAx] le one c)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d) :
    let b := s.v*(two*f)
    let e := two*(two*f)
    let X := s.tested x (two*f)
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] X.valid P H U U J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] a.check x e z) → (Γ ⊢[PRAAx] le z (X.minorValue H b e)) := by
  intro b e X sp pp valid factor
  have full := ((s.priced_width x hf price sp pp valid).impE hc).impE (matEq_refl U b b)
  unfold EntryFactor.check at factor
  ipra_rcases factor as ⟨ib,ic,eq,lower⟩
  exact le_trans lower (full_lower_rect valid.andE₂.andE₁ full ib ic eq)

#print axioms TracePair.minor_of_factor

end LeanProofs.IPRA.Analysis.PairedDiscriminants
