import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualDiagonal

/-! # Both width regimes for tests in trace-dual coordinates

The same field pairing gives the short test estimate through its
diagonal and the full test estimate through its determinant. In
the positive case the latter also gives a right inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalRowIndependence (subst_transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalBorderScale (subst_border)
open RationalDeterminantOrder (diagLe subst_diagLe)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalExceptionalImage (certificate)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSelectedTests
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)

structure TracePair (n : ℕ) where
  E : PTm n
  a : PTm n
  C : PTm n
  G : PTm n
  Y : PTm n
  v : PTm n

namespace TracePair

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V b e m τ M f R N c d : PTm n}

def trace (s : TracePair n) (h : PTm n) := basisTraceGram s.E s.C h

def tests (s : TracePair n) (h : PTm n) := dualTests s.Y (s.trace h) s.v two h

def pairing (s : TracePair n) (h : PTm n) :=
  matMul (dualRows (s.trace h) s.G s.Y s.v two h) s.Y (two*h) (s.v*h) (two*h)

def regular (s : TracePair n) (H h : PTm n) :=
  isRatField s.E s.a h ⋏ isStarAlg s.E s.a s.C h ⋏
    nonzero (determinant (s.trace h) h) ⋏ integerMatrix (s.trace h) h ⋏
    isBlockAlgMat s.E s.a s.v s.v h s.G ⋏ isBlockAlgMat s.E s.a s.v two h s.Y ⋏
    matEq H (traceForm (s.trace h) s.G s.v h) (s.v*h) (s.v*h)

def sizes (s : TracePair n) (h N c d : PTm n) :=
  blockDiagonal (s.pairing h) two h N ⋏ diagLe (ratInv (s.trace h) h) (identityMat h) h ⋏
    normIdentity s.E s.a (s.trace h) s.G s.Y s.v h c d

theorem budget (s : TracePair n) (x : Cut n)
    (hf : Γ ⊢[PRAAx] le one f)
    (cols : Γ ⊢[PRAAx] b ≐ s.v*(two*f)) (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (size : Γ ⊢[PRAAx] s.sizes (two*f) N x.term x.minor)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b) :
    let Z := s.tests (two*f)
    (Γ ⊢[PRAAx] x.prepared P H U V (forms H Z b e) b e m τ M f) →
    (Γ ⊢[PRAAx] certificate (values H Z x.extra b e x.q) R e x.q) →
    (Γ ⊢[PRAAx] testBound (metricGram H Z b e) e x.q N f x.term x.minor ⋏
      (le one x.term ⟶ x.fullTest H Z b e)) := by
  intro Z data cert
  unfold regular at reg
  unfold sizes at size
  ipra_rcases reg as ⟨field,star,nz,int,hg,hy,metric⟩
  ipra_rcases size as ⟨blocks,cap,value⟩
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have bound := dual_bound field star nz int hh hg hy metric value
  dsimp only at bound
  ipra_rcases bound as ⟨linear,det,positive⟩
  have diag := dual_diagonal star nz hg hy metric hh blocks cap
  dsimp only at diag
  ipra_rw [←cols,←rows] at linear using [subst_isBlockAlgMat,forms,subst_matMul,subst_transpose]
  ipra_rw [←cols,←rows] at det using [subst_rationalLE,subst_multiply,subst_scalarAbs,
    subst_determinant,subst_metricGram]
  ipra_rw [←cols,←rows] at positive using [subst_nonzero,subst_determinant,subst_metricGram]
  ipra_rw [←cols,←rows] at diag using [subst_diagLe,subst_border,subst_metricGram]
  have rel := matEq_symm (Γ := Γ) (matMul_id_left (forms H Z b e) e b)
  exact .andI (x.field_tests sp pp data cert field hu hv linear cols rows rel rel diag det)
    (.impI (.andI (positive.wk.impE .hyp0) det.wk))

#print axioms budget

end TracePair
end LeanProofs.IPRA.Analysis.PairedDiscriminants
