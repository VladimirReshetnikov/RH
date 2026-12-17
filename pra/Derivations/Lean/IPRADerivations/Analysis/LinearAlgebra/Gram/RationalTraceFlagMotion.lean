import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagPerpendicular
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagPullback
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceHermitian
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCell

/-! # The mixed search from character agreement on field-linear isometries

The stored isometry includes a positive correction. Move that correction
into the form, leaving both flag lists and the original cut unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalMetricGraph (isBlockHermitian_of_trace_symmetric)
open RationalMetricGraph.Coordinates (seed_target_field)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
open RationalTailSystem (MotionEvidence motionCharacters signTwists selectedSign selected_of_signs pulledForm probes_of_pullback)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n} {P A u N f X J i M m : PTm n}

def flagMetric (p : TraceProgram n) (A N u t h : PTm n) :=
  let T := basisTraceGram p.E p.C h
  let D := positiveAction A N p.g t h
  traceForm T (pulledForm T (lattice N p.g t h) D u h) u h

def flagMotionCharacters (p : TraceProgram n) (A X N u t h : PTm n) :=
  let F := inclusions (p.g*h) h (t*h)
  motionCharacters p.E p.a (p.flagMetric A N u t h) (matMul X F (u*h) (u*h) (t*h+h)) F u t h

def flagSignTwists (p : TraceProgram n) (A X N u t h M m : PTm n) :=
  let F := inclusions (p.g*h) h (t*h)
  signTwists p.E p.a (p.flagMetric A N u t h) (matMul X F (u*h) (u*h) (t*h+h)) F u t h M m

def flagSelectedSign (p : TraceProgram n) (A X N u t h M m : PTm n) :=
  let F := inclusions (p.g*h) h (t*h)
  selectedSign p.E p.a (p.flagMetric A N u t h) (matMul X F (u*h) (u*h) (t*h+h)) F u t h M m

private theorem CellSource.from_evidence (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (agree : let h := two*f
             let F := inclusions (p.g*h) h (z.blocks*h)
             MotionEvidence Γ p.E p.a (p.flagMetric A N u z.blocks h)
               (matMul X F (u*h) (u*h) (z.blocks*h+h)) F u z.blocks h) :
    Γ ⊢[PRAAx] flagCharacters X p.g u z.blocks (two*f) := by
  let h := two*f
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have width : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have star := a.field.andE₂.andE₁
  have sym := basisTraceGram_symmetric p.E p.a p.C h star
  have trace := symmetric_positive_nonzero _ h sym a.field.andE₂.andE₂.andE₂.andE₂
  have data := lattice_data N star.andE₁.andE₁ a.pos dim
  have nz : Γ ⊢[PRAAx] nonzero (determinant (lattice N p.g z.blocks h) (u*h)) :=
    le_congr (.eqRefl _) data.andE₂.andE₂.eqSymm (le_refl one)
  have flag := lattice_flag a.pos dim sym a.hn a.sim.andE₂
  have herm := isBlockHermitian_of_trace_symmetric star trace data.andE₁ flag.andE₁
  have std := seed_target_field dim star.andE₁
  have move := a.lin
  have iso := a.iso
  rw [a.motion] at move
  rw [a.motion,a.metric] at iso
  exact probes_of_pullback a.field.andE₁ star trace herm nz std lin a.nx move iso
    (extension_fixes _ _ width) flag.andE₂ agree

theorem CellSource.characters_of_motions (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (agree : Γ ⊢[PRAAx] p.flagMotionCharacters A X N u z.blocks (two*f)) :
    Γ ⊢[PRAAx] flagCharacters X p.g u z.blocks (two*f) :=
  a.from_evidence lin (.characters agree)

theorem CellSource.characters_of_selected_sign (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m))
    (laws : Γ ⊢[PRAAx] p.flagSelectedSign A X N u z.blocks (two*f) M m) :
    Γ ⊢[PRAAx] flagCharacters X p.g u z.blocks (two*f) :=
  a.from_evidence lin (.signs kept laws)

theorem CellSource.characters_of_signs (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m))
    (laws : Γ ⊢[PRAAx] p.flagSignTwists A X N u z.blocks (two*f) M m) :
    Γ ⊢[PRAAx] flagCharacters X p.g u z.blocks (two*f) :=
  a.characters_of_selected_sign lin kept (selected_of_signs laws)

theorem CellSource.rank_of_motions (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (rank : Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*(two*f)) (u*(two*f)) z.blocks (two*f))
    (value : Γ ⊢[PRAAx] p.termValue x z u N f X)
    (size : let h := two*f
            let M := sourceProducts X N p.g z.blocks h (u*h)
            Γ ⊢[PRAAx] x.minor ≐ cutSize M z.blocks h N x.rank)
    (agree : Γ ⊢[PRAAx] le x.rank z.blocks ⟶ p.flagMotionCharacters A X N u z.blocks (two*f)) :
    Γ ⊢[PRAAx] p.rankCell x z u N f X := by
  refine a.rank_of_search lin (.andI rank (.andI value (.andI size ?_)))
  exact .impI (a.wk.characters_of_motions lin.wk (agree.wk.impE (.hyp (by simp))))

#print axioms CellSource.characters_of_motions
#print axioms CellSource.characters_of_selected_sign
#print axioms CellSource.characters_of_signs
#print axioms CellSource.rank_of_motions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
