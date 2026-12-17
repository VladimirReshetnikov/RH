import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenTerms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagMotion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixVanish

/-! # A sign change forces an adapted trace contribution to vanish

Only the motion attached to the adapted row is used. Its residue
and correction need not be compared with any other row. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat_matMul isBlockAlgMat subst_isBlockAlgMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalBlockTriangular (zeroMat)
open RationalCoupled (traceSimilarity)
open RationalDeterminantOrder (dual_bounds)
open RationalIntegralPlane
open RationalLiftChainExchange (metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMetricGraph (isBlockHermitian_of_trace_symmetric)
open RationalMetricGraph.Coordinates (seed_target_field)
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
open RationalTailSystem (pulledForm selectedSign tested_all trace_nonsingular probes_of_pullback)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X A R g t f N E a C L P D q b i M m : PTm n}

def signMetric (A g t f N E C : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let T := basisTraceGram E C h
  let Y := positiveAction A N g t h
  traceForm T (pulledForm T (lattice N g t h) Y u h) u h

def selected (X A g t f N E a C M m : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let B := inclusions (g*h) h (t*h)
  selectedSign E a (signMetric A g t f N E C) (matMul X B (u*h) (u*h) (t*h+h)) B u t h M m

def isometric (X A g t f N E a C : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let d := u*h
  let W := traceForm (basisTraceGram E C h) (lattice N g t h) u h
  let T := positiveAction A N g t h
  le one g ⋏ isBlockAlgMat E a g g h A ⋏ isBlockAlgMat E a u u h X ⋏
    matEq (metricGram (metricGram W T d d) X d d) W d d

ipra_subst isometric [subst_isBlockAlgMat,subst_matEq,subst_metricGram,
  RationalStarAlgebraTraceForm.subst_traceForm,RationalStarAlgebraTraceForm.subst_basisTraceGram,
  subst_lattice,subst_positiveAction]

theorem isometric_of_single (geom : Γ ⊢[PRAAx] single X A R g t f N E a C L) :
    Γ ⊢[PRAAx] isometric X A g t f N E a C := by
  dsimp only [single] at geom
  ipra_rcases geom as ⟨pos,linA,_,lin,_,_,iso⟩
  exact .andI pos (.andI linA (.andI lin iso))

theorem position_of_isometric_sign (ord : Γ ⊢[PRAAx] TraceDiagram.orderAt E a C f D q b i)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (geom : Γ ⊢[PRAAx] isometric X A g t f N E a C)
    (nz : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m))
    (law : Γ ⊢[PRAAx] selected X A g t f N E a C M m) :
    Γ ⊢[PRAAx] position X g t f ≐ t := by
  let h := two*f
  let u := g+one+(t+t)
  have dim : Γ ⊢[PRAAx] u ≐ g+one+(t+t) := .eqRefl _
  have width : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by unfold u; ipra_ring
  dsimp only [isometric] at geom
  ipra_rcases geom as ⟨pos,linA,lin,iso⟩
  have order := ord.andE₂.andE₁
  have star := order.andE₂.andE₁
  have sym := basisTraceGram_symmetric E a C h star
  have bounds := dual_bounds sym order.andE₂.andE₂.andE₂.andE₂.andE₂
  have trace := symmetric_positive_nonzero _ h sym bounds.andE₁
  have data := lattice_data N star.andE₁.andE₁ pos dim
  have det : Γ ⊢[PRAAx] nonzero (determinant (lattice N g t h) (u*h)) :=
    le_congr (.eqRefl _) data.andE₂.andE₂.eqSymm (le_refl one)
  have flag := lattice_flag pos dim sym hn sim.andE₂
  have herm := isBlockHermitian_of_trace_symmetric star trace data.andE₁ flag.andE₁
  have std := seed_target_field dim star.andE₁
  have nx := isometry_nonzero (trace_nonsingular trace det) iso
  have corr := positive_linear N star.andE₁.andE₁ pos dim linA
  have move := isBlockAlgMat_matMul star.andE₁.andE₁ corr lin
  apply (tested_all _ _ _ _ _).iffMpr
  exact probes_of_pullback ord.andE₁ star trace herm det std lin nx move
    (matEq_trans (metricGram_right_factor _ _ _ _ _ _) iso)
    (extension_fixes _ _ width) flag.andE₂ (.signs nz law)

theorem position_of_sign (ord : Γ ⊢[PRAAx] TraceDiagram.orderAt E a C f D q b i)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (geom : Γ ⊢[PRAAx] single X A R g t f N E a C L)
    (nz : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m))
    (law : Γ ⊢[PRAAx] selected X A g t f N E a C M m) :
    Γ ⊢[PRAAx] position X g t f ≐ t :=
  position_of_isometric_sign ord sim hn (isometric_of_single geom) nz law

theorem zero_of_failed_sign (ord : Γ ⊢[PRAAx] TraceDiagram.orderAt E a C f D q b i)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (geom : Γ ⊢[PRAAx] single X A R g t f N E a C L)
    (bad : Γ ⊢[PRAAx] neg (position X g t f ≐ t))
    (law : Γ ⊢[PRAAx] selected X A g t f N E a C M m) :
    Γ ⊢[PRAAx] matEq M (zeroMat m m) m m :=
  matEq_of_double_neg (.impI (bad.wk.impE (position_of_sign ord.wk sim.wk hn.wk geom.wk
    Prf.hyp0 law.wk)))

#print axioms position_of_isometric_sign
#print axioms position_of_sign
#print axioms zero_of_failed_sign

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
