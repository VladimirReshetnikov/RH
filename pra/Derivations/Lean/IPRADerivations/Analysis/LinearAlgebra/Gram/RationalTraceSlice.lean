import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartComparison

/-! # Compute the two lift blocks and their integral preimages from a chart -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegralSplitting (head)
open RationalLevelColumns (lifts)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra
open RationalMetricGraph (split_lift)
open RationalPositiveDefiniteInverse (ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k d : PTm n}

def slice (l : TraceLift n) (R P V F a b : PTm n) :=
  {l with
    a := a
    A := subMat R zero zero a l.m
    B := subMat R zero l.m a l.k
    C := subMat P zero zero b l.m
    D := subMat P zero l.m b l.k
    X := subMat V zero zero l.m b
    Z := subMat V l.m zero l.k b
    F := F
    L := ratInv F b}

def columns (l : TraceLift n) (b : PTm n) :=
  integerRect l.X l.m b ⋏ integerRect l.Z l.k b ⋏
    lifts l.A l.B l.C l.D l.F l.X l.Z l.a b l.m l.k b

theorem recover (A r : PTm n) (width : Γ ⊢[PRAAx] m+k ≐ d) :
    Γ ⊢[PRAAx] matEq A (hcatMat (subMat A zero zero r m) (subMat A zero m r k) r m k) r d := by
  have eq := matEq_hcat_subMat (Γ := Γ) A r m k
  ipra_rw [width] at eq using [subst_matEq]
  exact eq

theorem slice_columns {l : TraceLift n} {R P V a b a' b' : PTm n}
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ d)
    (rows : Γ ⊢[PRAAx] a ≐ a') (cols : Γ ⊢[PRAAx] b ≐ b')
    (iv : Γ ⊢[PRAAx] integerRect V d b')
    (ker : Γ ⊢[PRAAx] matEq (matMul R V a' d b') (zeroMat a' b') a' b') :
    Γ ⊢[PRAAx] (l.slice R P V (matMul P V b' d b') a b).columns b := by
  ipra_rw [← cols] at iv using [subst_integerRect]
  ipra_rw [← rows,← cols] at ker using [subst_matEq,subst_matMul,subst_zeroMat]
  have eq := matMul_congr (.eqRefl P) (.eqRefl V) cols (.eqRefl d) cols
  exact split_lift iv width.eqSymm ker (matEq_of_eq eq) (recover R a width) (recover P b width)

def fromChart (l : TraceLift n) (z : FrameModel n) (g u h : PTm n) :=
  let d := u*h
  let p := g*h
  let r := z.blocks*h
  let R := z.constraints p h d
  l.slice R (z.projected p h d) (head R (r+r) d) (z.image p h d)
    ((z.blocks+z.blocks)*h) ((g+one)*h)

theorem chart_maps (l : TraceLift n) (z : FrameModel n) (g u h : PTm n)
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ u*h) :
    let y := l.fromChart z g u h
    Γ ⊢[PRAAx] TraceProgram.chartMaps z g u h (y.image ((g+one)*h)) y.kernel :=
  .andI (recover _ _ width) (recover _ _ width)

#print axioms slice_columns
#print axioms chart_maps

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
