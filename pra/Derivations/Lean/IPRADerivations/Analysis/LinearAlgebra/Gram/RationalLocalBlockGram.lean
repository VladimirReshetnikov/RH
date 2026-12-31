import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticTraceMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalClassFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralApproximationImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralStarAdjoint

/-! # Local integrality of the Gram operator and its inverse-column images

At a prime p write Y = gA with g an isometry and A integral.
Then G = A†A is integral, and so is Gv whenever v approximates
an inverse column of A modulo integral columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis subst_integerBasis integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation (integral_rect_adjoint)
open RationalMetricGraph (TraceOrder)
open RationalNegacyclic (integer_standard)
open RationalProjectedEnergy (blockGram)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram isStarAlg subst_isStarAlg
  stdCol subst_stdCol)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h p g Y U t s : PTm n} {V : PTm 2}

def traceBasis (E a C h : PTm n) :=
  le one h ⋏ isStarAlg E a C h ⋏ integerBasis E h ⋏ integerMatrix C h ⋏
    matEq a (stdCol h zero) h one ⋏ unitDual (basisTraceGram E C h) h

ipra_subst traceBasis [subst_isStarAlg,subst_integerBasis,subst_integerMatrix,subst_matEq,
  subst_stdCol,subst_unitDual,subst_basisTraceGram]

theorem trace_basis (T : TraceOrder n) (h : PTm n)
    (v : Γ ⊢[PRAAx] T.valid) (dim : Γ ⊢[PRAAx] T.dim ≐ h)
    (unit : Γ ⊢[PRAAx] matEq T.a (stdCol T.dim zero) T.dim one) :
    Γ ⊢[PRAAx] traceBasis T.E T.a T.C h := by
  ipra_rw [←dim] using [subst_traceBasis]
  have d := T.unit_dual T.dim v (.eqRefl _)
  unfold TraceOrder.valid RationalMetricGraph.boundedOrder at v
  ipra_rcases v as ⟨hh,alg,basis,ic,_⟩
  exact .andI hh (.andI alg (.andI basis (.andI ic (.andI unit d))))

theorem integral_frame_adjoint (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (y : Γ ⊢[PRAAx] regularGL E a U h Y)
    (f : Γ ⊢[PRAAx] localFrame E a (basisTraceGram E C h) p g Y U h) :
    let m := U*h
    let W := RationalStarAlgebraTraceForm.blockMetric (basisTraceGram E C h) U h
    Γ ⊢[PRAAx] integralRect p
      (RationalMetricTraceInequalities.rectMetricAdjoint W W (frame g Y m) m m) m m := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,basis,ic,unit,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have reg := regular_frame star.andE₁ f.andE₁.andE₁ y
  exact integral_rect_adjoint hp basis hh unit ic star nz reg.andE₁ f.andE₂

theorem integral_local_gram (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (y : Γ ⊢[PRAAx] regularGL E a U h Y)
    (f : Γ ⊢[PRAAx] localFrame E a (basisTraceGram E C h) p g Y U h) :
    Γ ⊢[PRAAx] integralRect p (blockGram (basisTraceGram E C h) Y U h) (U*h) (U*h) :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (frame_gram _ g Y U h f.andE₁.andE₁.andE₂ f.andE₁.andE₂)
    (integralRect_matMul _ _ _ _ _ _ hp (integral_frame_adjoint hp b y f) f.andE₂)

theorem integral_local_image (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (y : Γ ⊢[PRAAx] regularGL E a U h Y)
    (f : Γ ⊢[PRAAx] localFrame E a (basisTraceGram E C h) p g Y U h)
    (near : Γ ⊢[PRAAx] nearInverse p (frame g Y (U*h)) V U h t)
    (hs : Γ ⊢[PRAAx] lt s U) :
    let m := U*h
    let G := blockGram (basisTraceGram E C h) Y U h
    Γ ⊢[PRAAx] integralRect p (matMul G (inst2 V s t) m m one) m one := by
  have pos := lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hs b.andE₁)
  have nz := frame_nonzero g Y _ f.andE₁.andE₁.andE₂ y.andE₂
  exact (integral_of_local_gram p _ _ _ _ _ _ _ hp f.andE₂ nz (integral_frame_adjoint hp b y f)
    (integral_of_integer hp (integer_standard pos)) (near_inverse_at near hs)
    (wellFormedRect_matMul _ _ _ _ _) (frame_gram _ g Y U h f.andE₁.andE₁.andE₂ f.andE₁.andE₂)).andE₂

#print axioms trace_basis
#print axioms integral_frame_adjoint
#print axioms integral_local_gram
#print axioms integral_local_image

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
