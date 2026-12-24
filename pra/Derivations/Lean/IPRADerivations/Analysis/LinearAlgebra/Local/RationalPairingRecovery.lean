import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFactoredRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlannedComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope

/-! # Recovery from a nonsingular pairing at the chosen precision -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlaceScale (recoveryCost)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalBlockTriangular (matAdd)
open RationalEmbeddedLength (entries)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {Q R c G H W P E C J Z : PTm 1}
variable {U B r : PTm 1}

/-- U and Z are bounds after removing the common denominator Q.
The floor on the comparison constant uses only the exact pairing. -/
def pairingThreshold (p : OrderProgram) (H U Z T : PTm 1) :=
  let C := succ (RationalEntryHeight.height (ratInv H p.d) p.d p.d)
  recoveryCost p.d C U Z (factor p.d p.D) + T

theorem SquareRecovery.of_pairing (J T : PTm 1)
    (hd : le one p.d ∈ theory M x) (hu : le one U ∈ theory M x)
    (hr : le two r ∈ theory M x) (b : le one B ∈ theory M x)
    (nz : RationalPrimeValuation.nonzero (determinant H p.d) ∈ theory M x) :
    let s := PeakPlan.choose p r J B (pairingThreshold p H U Z T)
    let Q := s.Q r B
    entries W p.d p.d (U*Q) ∈ theory M x →
    entries E p.d p.d (Q*Z) ∈ theory M x →
    matEq (scaleMat (natCode (Q*Q)) H p.d p.d)
      (matAdd (matMul W G p.d p.d p.d) E p.d p.d) p.d p.d ∈ theory M x →
    SquareRecovery M x p G (s.R r B) := by
  intro s Q dual err approx
  let P := ratInv H p.d
  let C := succ (RationalEntryHeight.height P p.d p.d)
  let t := pairingThreshold p H U Z T
  have a := (PeakPlan.choose_precision p J t hr b).1
  have pos := ipra_fact [pow := a.power,hx := a.scale,h := a.enough] =>
    le_trans (pw_one_le hx _) (le_trans pow h)
  refine of_factor (P := P) (C := C) hd ?_ hu a.denom pos a.eq ?_ ?_ ?_ dual err approx
  · ipra_derive []
    exact Common.one_le_succ _
  · ipra_derive [lo := PeakPlan.choose_comparison p r J B t]
    exact le_trans (le_add_right _ _) lo
  · exact ipra_fact [nz] => ratInv_mul_left H p.d nz
  · ipra_derive []
    exact RationalEntryHeight.envelope P p.d p.d

#print axioms SquareRecovery.of_pairing

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
