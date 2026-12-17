import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftData

/-! # Verify the lift equations on the computed cut -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd subst_zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

/-- Corrections to the test, image, metric and projection equations. -/
structure Corrections (n : ℕ) where
  test : PTm n
  image : PTm n
  metric : PTm n
  projection : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O j t τ T M N f : PTm n}

def projection (l : TraceLift n) (s : TracePair n) (z : Corrections n)
    (H J O j t f : PTm n) :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  let E := forms H (s.tests h) b e
  let Q := constraints l.A l.B l.C l.D E l.a b e l.m l.k
  Cut.projection l.A l.B l.C l.D H J E l.G l.Y l.W z.image z.metric l.a b e l.m l.k j t ⋏
    matEq l.W (matAdd (matMul O (l.image b) j b d) (matMul z.projection Q j (l.a+e) d) j d) j d

def volume (l : TraceLift n) (x : CutData n) (H b τ f : PTm n) :=
  let D := disc H l.F b b
  matEq (matMul l.L l.F b b b) (identityMat b) b b ⋏
    le (RationalIntegralProjection.rank (vcatMat l.A l.C l.a b l.m) (l.a+b) l.m) (two*x.rank*f) ⋏
    le (pw (τ*x.index) two*magnitude D) (pw (x.minor*l.scale) two*denominatorOf D)

def checks (l : TraceLift n) (x : CutData n) (s : TracePair n) (z : Corrections n)
    (H J O j t τ T N f : PTm n) :=
  l.norm x s N f ⋏ l.testRows s H f z.test ⋏ l.projection s z H J O j t f ⋏
    l.volume x H (s.v*(two*f)) τ f ⋏ le one x.index ⋏ T ≐ x.index*l.weight

theorem lifted (l : TraceLift n) (x : CutData n) (s : TracePair n) (z : Corrections n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V)
    (ok : Γ ⊢[PRAAx] l.checks x s z H J O j t τ T N f) :
    let b := s.v*(two*f)
    let e := two*(two*f)
    let y := l.side x s H U V M f j
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] s.priced y H (two*f) N x.term x.minor ⋏
      y.lifted P H U V J O b j t e τ T M N f l.kernel (l.image b) l.a (l.m+l.k)) := by
  intro b e y sp pp
  unfold checks at ok
  ipra_rcases ok as ⟨size,rows,proj,vol,hi,clear⟩
  refine .andI (l.price x s U V j reg hm size rows) ?_
  dsimp only [testRows] at rows
  ipra_rcases rows as ⟨ix,iz,src,ir,eq⟩
  have hd := Common.one_le_mul _ _ size.andE₂.andE₁ size.andE₂.andE₂.andE₁
  have sz := s.scale_sizes l.scale size.andE₁
  exact ((l.integral x).field_side s hf (.eqRefl _) (.eqRefl _) reg sz hu hv hd hi clear
    proj.andE₁ proj.andE₂ sp pp vol.andE₁ ix iz hm src ir eq vol.andE₂.andE₁ vol.andE₂.andE₂).andE₁

theorem change_dimensions
    {y : Side n} {b e R A r d r' d' : PTm n}
    (lift : Γ ⊢[PRAAx] y.lifted P H U V J O b j t e τ T M N f R A r d)
    (hr : Γ ⊢[PRAAx] r ≐ r') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] y.lifted P H U V J O b j t e τ T M N f R A r' d' := by
  refine .andI lift.andE₁ ?_
  ipra_rw [←hr,←hd] using [subst_integerRect,subst_matEq,subst_matMul,subst_zeroMat]
  exact lift.andE₂

#print axioms lifted
#print axioms change_dimensions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
