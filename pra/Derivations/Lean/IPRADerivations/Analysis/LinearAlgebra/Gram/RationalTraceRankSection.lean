import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellSubstitution
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphRead

/-! # Determine the section by the cut rank

At or below the number of hyperbolic pairs use a common tail.
Above that threshold use the full product. Both computations use
the same trace metric and motion. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open TraceDiagram (readFrame)
open RationalBlockMatrices (subst_vcatMat)
open RationalIntegralPlane (inclusions sourceColumns subst_inclusions subst_sourceColumns)
open RationalIntegralSplitting (subst_head)
open RationalMatrixAlgebra (subst_matMul)
open RationalMetricGraph (Coordinates)
open RationalStarAlgebraTraceForm (traceForm subst_traceForm subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def choose (r b L H : PTm n) :=
  let low := monus one (monus r b)
  low*L + monus one low*H

private theorem choose_low {r b : PTm n} (L H : PTm n) (h : Γ ⊢[PRAAx] le r b) :
    Γ ⊢[PRAAx] choose r b L H ≐ L := by
  have e := (congrMonus (.eqRefl one) h).eqTrans (monus_zero _)
  dsimp only [choose]
  ipra_rw [e,monus_self one]
  ipra_ring

private theorem choose_high {r b : PTm n} (L H : PTm n) (h : Γ ⊢[PRAAx] lt b r) :
    Γ ⊢[PRAAx] choose r b L H ≐ H := by
  have e := Common.one_le_monus_of_lt b r h
  unfold le at e
  dsimp only [choose]
  ipra_rw [e,monus_zero one]
  ipra_ring

def lowerSection (z : FrameModel n) (T g u h r : PTm n) :=
  let m := r*h
  let k := monus (z.blocks*h) m
  let w := m+k
  TraceProgram.sharedSection (traceForm T z.metric u h) (inclusions (g*h) h w)
    (sourceColumns z.motion (g*h) h w (u*h)) (u*h) m k

def byRank (z : FrameModel n) (T g u h r : PTm n) :=
  choose r z.blocks (z.lowerSection T g u h r) (z.traceHead T (g*h) h (u*h))

theorem byRank_shared (z : FrameModel n) (T g u h r : PTm n) (hr : Γ ⊢[PRAAx] le r z.blocks) :
    Γ ⊢[PRAAx] z.byRank T g u h r ≐ z.lowerSection T g u h r :=
  choose_low _ _ hr

theorem byRank_full (z : FrameModel n) (T g u h r : PTm n) (hr : Γ ⊢[PRAAx] lt z.blocks r) :
    Γ ⊢[PRAAx] z.byRank T g u h r ≐ z.traceHead T (g*h) h (u*h) :=
  choose_high _ _ hr

theorem read_byRank (z : FrameModel 2) (T g u h r : PTm 2) (w a : PTm n) :
    inst2 (z.byRank T g u h r) w a = (readFrame z w a).byRank (inst2 T w a) (inst2 g w a)
      (inst2 u w a) (inst2 h w a) (inst2 r w a) := by
  simp [byRank,choose,lowerSection,readFrame,traceHead,Coordinates.system,Coordinates.compose,
    Coordinates.weighted,inst2,one,subst_vcatMat,subst_matMul,subst_head,subst_blockMetric,
    subst_traceForm,subst_inclusions,subst_sourceColumns,TraceProgram.subst_sharedSection]

#print axioms byRank_shared
#print axioms byRank_full
#print axioms read_byRank

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
