import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceComparison

/-! # Trace frame conditions shared by the two matrix estimates -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalMetricGraph (powerBasis)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalIntegralBlocks (integerRect)
open RationalSelectedTests (values)

structure Frames (n : ℕ) where
  O : PTm n
  E : PTm n
  F : PTm n
  F' : PTm n
  τ : PTm n
  σ : PTm n
  forward : Side.Frame n
  back : Side.Frame n

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {r : PairRow n}
variable {U N h c d : PTm n} {x : Side n}

def testedMinor (p : TraceProgram n) (x : Side n) (U N h c d : PTm n) :=
  let s := p.moving U N h
  let b := s.v*h
  let e := two*h
  let q := x.cut.q
  s.sizes h N c d ⋏ le one d ⋏ integerRect x.entries e q ⋏
    matEq (values (p.metric N h) (s.tests h) x.cut.extra b e q) x.entries e q ⋏
    le (pw x.cut.minor two) (pw (s.discriminant h) s.v*pw d two)

theorem priced (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (act : Γ ⊢[PRAAx] p.action N h U) (cost : Γ ⊢[PRAAx] p.testedMinor x U N h c d) :
    Γ ⊢[PRAAx] (p.moving U N h).priced x (p.metric N h) h N c d :=
  .andI (of_action hn field act).andE₁ cost

def joint (p : TraceProgram n) (h : PTm n) :=
  traceForm (basisTraceGram p.E p.C h) p.form p.blocks h

def frames (p : TraceProgram n) (r : PairRow n) (z : Frames n) (V a : PTm n) :=
  let h := two*r.f
  let j := p.blocks*h
  let X := p.side p.left p.U r.N h
  let Y := p.side p.right V r.N h
  p.fieldData h ⋏ powerBasis p.E h ⋏
  p.action r.N h p.U ⋏
  p.testedMinor p.left p.U r.N h r.x.cut.term r.x.cut.minor ⋏
  p.testedMinor p.right V r.N h r.y.cut.term r.y.cut.minor ⋏
  isBlockAlgMat p.E p.a p.blocks p.blocks h p.form ⋏ integerMatrix p.form j ⋏
  isBlockAlgMat p.E p.a p.blocks (p.g+one) h z.O ⋏
  symmetric (p.joint h) j ⋏ positivePivots (p.joint h) j ⋏
  z.forward.valid X Y z.E z.F z.F' j p.width a r.M z.σ ⋏
  z.back.valid Y X z.E z.F' z.F j p.width a r.M z.τ ⋏
  le one p.left.cut.weight

theorem dimension (p : TraceProgram n) {f : PTm n} (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le one ((p.g+one)*(two*f)) :=
  Common.one_le_mul _ _ (le_trans (le_refl one) (le_add_left _ _))
    (Common.one_le_mul _ _ Common.one_le_two hf)

#print axioms priced
#print axioms dimension

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
