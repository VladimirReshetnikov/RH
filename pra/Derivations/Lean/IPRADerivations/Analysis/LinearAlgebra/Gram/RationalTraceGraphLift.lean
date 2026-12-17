import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftResidual

/-! # Adjoin computed generator coordinates to an integral lift

Use the graph presentation for the first cut. The original constraint
and image act on the lower block, with the same image matrix F. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockTriangular (zeroMat)
open RationalGraphKernel (first second pad graph_zero pad_mul pad_test pad_projection leading_block)
open RationalInnerInverse (agrees)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_zero)
open RationalKernelGram (sameRestriction)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)} {l : TraceLift n} {s : TracePair n}
variable {Q D V F L a b e d j t H J O f : PTm n}

def graph (l : TraceLift n) (Q D V F L a b e d j : PTm n) :=
  {l with
    a := l.m+a
    k := d
    A := first a l.m
    B := second Q L a l.m d
    C := zeroMat b l.m
    D := D
    X := matMul L V l.m d b
    Z := V
    F := F
    L := ratInv F b
    R := pad l.R e l.m d
    W := pad l.W j l.m d}

theorem graph_columns (e j : PTm n)
    (il : Γ ⊢[PRAAx] integerRect L l.m d)
    (iv : Γ ⊢[PRAAx] integerRect V d b)
    (ker : Γ ⊢[PRAAx] matEq (matMul Q V a d b) (zeroMat a b) a b)
    (image : Γ ⊢[PRAAx] matEq (matMul D V b d b) F b b) :
    Γ ⊢[PRAAx] (l.graph Q D V F L a b e d j).columns b := by
  let X := matMul L V l.m d b
  refine .andI (integer_mul il iv) (.andI iv (.andI (graph_zero L l.m ker) ?_))
  exact matEq_trans (pad_mul D (vcatMat X V l.m d b) b l.m d b)
    (matEq_trans (matMul_congr_right D b d b (bot X V l.m d b)) image)

theorem graph_restricted (V F : PTm n)
    (ir : Γ ⊢[PRAAx] integerRect l.R (two*(two*f)) d)
    (tests : let b := s.v*(two*f)
             let e := two*(two*f)
             let E := forms H (s.tests (two*f)) b e
             Γ ⊢[PRAAx] agrees (matMul E D e b d) l.R Q e a d)
    (level : let b := s.v*(two*f)
             let e := two*(two*f)
             let E := forms H (s.tests (two*f)) b e
             let T := vcatMat Q (matMul E D e b d) a e d
             Γ ⊢[PRAAx] agrees (matMul l.G l.W t j d) (matMul l.Y L t l.m d) T t (a+e) d)
    (shared : let b := s.v*(two*f)
              let e := two*(two*f)
              let E := forms H (s.tests (two*f)) b e
              let T := vcatMat Q (matMul E D e b d) a e d
              Γ ⊢[PRAAx] integerRect l.W j d ⋏
                sameRestriction (metricGram H D b d) (metricGram J l.W j d) T (a+e) d ⋏
                agrees l.W (matMul O D j b d) T j (a+e) d) :
    let y := l.graph Q D V F L a (s.v*(two*f)) (two*(two*f)) d j
    Γ ⊢[PRAAx] y.restricted s H J O j t f := by
  intro y
  have proj := pad_projection L l.m shared
  exact .andI (integer_hcat (integer_zero _ _) ir) (.andI (pad_test L l.m tests)
    (.andI proj.andE₁ (.andI (leading_block level) proj.andE₂)))

#print axioms graph_columns
#print axioms graph_restricted

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
