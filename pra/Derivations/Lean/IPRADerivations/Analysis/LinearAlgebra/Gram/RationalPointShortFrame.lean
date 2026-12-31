import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointUnitFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoveringRadius

/-! # A short regular frame for every finitely supported point

The Gram matrix is integral because the same full rank frame belongs
to every prescribed local lattice. Testing the Gram matrix directly
avoids increasing the support to contain the codes of the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalCovering (frameScale subst_frameScale frame_of_error)
open RationalDeterminantOrder (dualWitness subst_dualWitness)
open RationalIntegralBlocks (integerRect subst_integerRect integer_of_rectTests rectTests)
open RationalKroneckerProduct (symmetric_matKron)
open RationalMatrixAlgebra
open RationalPositiveDefiniteEquivalence (symmetric_identityMat positivePivots_blockMetric)
open RationalProjectedEnergy (blockGram subst_blockGram blockNorm)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
variable {E a C U h D t X r K : PTm n}

def shortPointFrame (L : PTm 2) (E C U h D t K : PTm n) :=
  pointFrame L E (basisTraceGram E C h) U h D t (frameScale (U*h) U K)

ipra_subst shortPointFrame [subst_pointFrame,subst_basisTraceGram,subst_frameScale]

theorem short_point_bound (hu : Γ ⊢[PRAAx] le one U) (big : Γ ⊢[PRAAx] le (num 5) (U*K))
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let m := U*h
    let Y := shortPointFrame L E C U h D t K
    Γ ⊢[PRAAx] regularGL E a U h Y ⋏
      rationalLE (blockNorm (basisTraceGram E C h) Y U h) (natCode (num 4*U*(m*m*K*(m*m*K)))) := by
  intro m Y
  let H := basisTraceGram E C h
  have err := pointFrame_error (frameScale m U K) b f w ix
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,_,_,_,dual⟩
  have sym := symmetric_matKron (identityMat U) H U h (symmetric_identityMat U) dual.andE₁
  have pos := positivePivots_blockMetric H U h dual.andE₁ dual.andE₂.andE₁
  have size : Γ ⊢[PRAAx] le U (U*h) := by ipra_le 𝔞 U*sl hh
  have bound := frame_of_error sym pos (le_trans hu size) size big err
  exact .andI (.andI (pointFrame_regular L H U D t _ star.andE₁.andE₁) bound.andE₁) bound.andE₂

theorem pointFrame_integer_gram {q : PTm n} (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h)
    (reg : Γ ⊢[PRAAx] regularGL E a U h (pointFrame L E (basisTraceGram E C h) U h D t q)) :
    let H := basisTraceGram E C h
    Γ ⊢[PRAAx] integerRect (blockGram H (pointFrame L E H U h D t q) U h) (U*h) (U*h) := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [b,f,w,ix,reg] using [rectTests,subst_prime,subst_integralRect,
    subst_blockGram,subst_pointFrame,subst_basisTraceGram,subst_traceBasis,subst_regularGL,
    subst_isometricPoint,subst_dualWitness,subst_integerRect]
  exact integral_local_gram hp b reg (pointFrame_local (Syn.shift q) hp b f w ix)

theorem short_point_closed (L : PTm 2) (E a C U h D t X r K : PTm n) :
    let H := basisTraceGram E C h
    let Y := shortPointFrame L E C U h D t K
    let m := U*h
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ n
      (le one U ⟶ le (num 5) (U*K) ⟶ traceBasis E a C h ⟶
       isometricPoint L E a H U h D t ⟶ dualWitness H X h r K ⟶ integerRect X r h ⟶
       regularGL E a U h Y ⋏
         rationalLE (blockNorm H Y U h) (natCode (num 4*U*(m*m*K*(m*m*K)))) ⋏
         integerRect (blockGram H Y U h) m m) := by
  intro H Y m
  refine closeUniv n ?_
  ipra_enter [hu,big,b,f,w,ix]
  have y := short_point_bound hu big b f w ix
  exact .andI y.andE₁ (.andI y.andE₂ (pointFrame_integer_gram b f w ix y.andE₁))

#print axioms subst_shortPointFrame
#print axioms short_point_bound
#print axioms pointFrame_integer_gram
#print axioms short_point_closed

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
