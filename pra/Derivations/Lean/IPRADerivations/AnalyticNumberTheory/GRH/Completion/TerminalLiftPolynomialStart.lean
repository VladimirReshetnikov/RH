import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassSource

/-! # A constant polynomial for every entry of the initial vector

The initial digit chooses a class and a copy. The output column
chooses the column of the rational table. These three indices suffice
to construct the seed before the observation is evaluated. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open RationalBlockMatrices (subMat subst_subMat)
open RationalConstantEvaluation (constantColumn constantColumn_close evaluated)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalLiftResidual (close subst_close)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Family) (Y r L g f : PTm 2)

def sourceBlock (b j l v : PTm n) :=
  let offset := (inst2 L l v*inst2 g l v+inst2 f l v)*b
  subMat (inst2 Y l v) offset (inst2 r j v) b one

ipra_subst sourceBlock [subst_subMat,subst_inst2,one]

theorem source_block_at (d : Data n) (A T t a W J D y i j h U v l b : PTm n)
    (dim : Γ ⊢[PRAAx] s.program.width (observationInput t a W J D y i j h U (info d A T v)) zero ≐ b) :
    let x := observationInput t a W J D y i j h U (info d A T v)
    Γ ⊢[PRAAx] inst2 (s.classSource Y r L g f).program.source l x ≐
      matrix (sourceBlock Y r L g f b j l v) b one := by
  intro x
  let offset := s.program.blockOffset (labelReader L) (labelReader g) (labelReader f)
  refine (s.program.source_at (labelReader Y) (columnReader r) offset l x).eqTrans ?_
  have read := label_read (Γ := Γ) d A T t a W J D y i j h U v l
  unfold offset x
  ipra_rw [s.program.block_offset,read Y,read L,read g,read f,
    column_read d A T t a W J D y i j h U v l r,dim] using [subst_matrix,subst_subMat]

theorem initial_close (d : Data n) (A T t a W J D y i j h U v l b m z q : PTm n)
    (dim : Γ ⊢[PRAAx] s.program.width (observationInput t a W J D y i j h U (info d A T v)) zero ≐ b)
    (hm : Γ ⊢[PRAAx] le one m) (hq : Γ ⊢[PRAAx] le one q) :
    let x := observationInput t a W J D y i j h U (info d A T v)
    let H := constantColumn (sourceBlock Y r L g f b j l v) b m
    Γ ⊢[PRAAx] close (evaluated H b m z) (inst2 (s.classSource Y r L g f).program.source l x)
      b zero zero one q := by
  intro x H
  unfold x
  ipra_rw [s.source_block_at Y r L g f d A T t a W J D y i j h U v l b dim] using [subst_close]
  exact constantColumn_close _ _ _ _ _ hm hq

#print axioms subst_sourceBlock
#print axioms source_block_at
#print axioms initial_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
