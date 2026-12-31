import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePrimeTests

/-! # Global Gram integrality from a finite table of local isometries -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integerRect subst_integerRect integer_of_rectTests rectTests)
open RationalMatrixAlgebra
open RationalProjectedEnergy (blockGram subst_blockGram integralImages)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L V : PTm 2} {E a C Y U h D t s : PTm n}

theorem global_gram (b : Γ ⊢[PRAAx] traceBasis E a C h) (y : Γ ⊢[PRAAx] regularGL E a U h Y)
    (f : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) Y U h D t) :
    Γ ⊢[PRAAx] integerRect (blockGram (basisTraceGram E C h) Y U h) (U*h) (U*h) := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [b,y,f] using [rectTests,subst_prime,subst_integralRect,
    subst_blockGram,subst_basisTraceGram,subst_traceBasis,subst_regularGL,subst_frameTests]
  exact integral_local_gram hp b y (frame_at_prime hp b f)

theorem global_image (b : Γ ⊢[PRAAx] traceBasis E a C h) (y : Γ ⊢[PRAAx] regularGL E a U h Y)
    (f : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) Y U h D t)
    (v : Γ ⊢[PRAAx] patched L V Y U h D t) (hs : Γ ⊢[PRAAx] lt s U) :
    let G := blockGram (basisTraceGram E C h) Y U h
    Γ ⊢[PRAAx] integerRect (matMul G (inst2 V s t) (U*h) (U*h) one) (U*h) one := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [b,y,f,v,hs] using [rectTests,subst_prime,subst_integralRect,
    subst_matMul,subst_inst2,subst_blockGram,subst_basisTraceGram,subst_traceBasis,
    subst_regularGL,subst_frameTests,subst_patched]
  exact integral_local_image hp b y (frame_at_prime hp b f) (near_at_prime hp b.andE₁ f v) hs

theorem global_images (b : Γ ⊢[PRAAx] traceBasis E a C h) (y : Γ ⊢[PRAAx] regularGL E a U h Y)
    (f : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) Y U h D t)
    (v : Γ ⊢[PRAAx] patched L V Y U h D t) :
    Γ ⊢[PRAAx] integralImages (blockGram (basisTraceGram E C h) Y U h) V U (U*h) t := by
  unfold integralImages
  ipra_enter [hs] with [b,y,f,v] using [subst_integerRect,subst_matMul,subst_inst2,
    subst_blockGram,subst_basisTraceGram,subst_traceBasis,subst_regularGL,subst_frameTests,subst_patched]
  exact global_image b y f v hs

#print axioms global_gram
#print axioms global_image
#print axioms global_images

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
