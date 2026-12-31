import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBinaryImaginary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace

/-! # The imaginary action in the moving ordinary trace order

The binary cyclotomic factor provides the same square root of minus the
identity for every permitted twist. Only the order certificate is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceExtension (oddPart)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open RationalBlockTriangular (matNeg)
open RationalCoupled (imaginary)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalMetricGraph.TraceOrder (binary binaryUnit binary_imaginary binary_imaginary_unit
  cyclotomic_tensor_unit standard_unit)
open RationalQuadratic (certificate certificate_valid)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imaginaryUnit (d X : PTm n) : PTm n :=
  let A := certificate (coefficient d) d
  let a := binaryIndex X
  (binary a).extend (oddPart A (ternaryIndex X)) (binaryUnit a)

def imaginaryMatrix (d X : PTm n) : PTm n :=
  regRep (atLevel d X).E (two*fullCount (num 18480) X) (imaginaryUnit d X)

theorem odd_integral (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let B := oddPart (certificate (coefficient d) d) (ternaryIndex X)
    Γ ⊢[PRAAx] B.valid ⋏ integerRect B.a B.dim one := by
  let A := certificate (coefficient d) d
  have v : Γ ⊢[PRAAx] A.valid := certificate_valid (coefficient_spec res).andE₁
  have u := standard_unit (A := A) v.andE₁ rfl
  have c11 := cyclotomic_tensor_unit (A := A) 10 (by decide) (le_refl one) (.andI v u)
  have c7 := cyclotomic_tensor_unit 6 (by decide) (le_refl one) c11
  have c5 := cyclotomic_tensor_unit 4 (by decide) (le_refl one) c7
  exact cyclotomic_tensor_unit 2 (by decide)
    (pw_one_le (num_le (a := 1) (b := 3) (by decide)) (ternaryIndex X)) c5

theorem imaginary_unit (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let T := atLevel d X
    Γ ⊢[PRAAx] imaginary T.E T.a T.C (two*fullCount (num 18480) X) (imaginaryUnit d X) :=
  binary_imaginary_unit (binaryIndex X) (odd_integral d X res).andE₁ (dimension d X)

theorem imaginary_matrix (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let h := two*fullCount (num 18480) X
    let J := imaginaryMatrix d X
    Γ ⊢[PRAAx] integerRect J h h ⋏ matEq (matMul J J h h h) (matNeg (identityMat h) h h) h h := by
  have c3 := odd_integral d X res
  exact binary_imaginary (binaryIndex X) c3.andE₁ c3.andE₂ (dimension d X)

#print axioms odd_integral
#print axioms imaginary_unit
#print axioms imaginary_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
