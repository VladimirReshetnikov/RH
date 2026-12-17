import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramKernelCorrection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSlicedGeometry

/-! # Recover the lift corrections from equations on two kernels

The selected forms are tested on the initial kernel. The other three
comparisons use its intersection with the kernel of those forms. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees adjustment adjust agreement_of_adjustment)
open RationalIntegralBlocks (integerRect)
open RationalKernelGram (sameRestriction multiplier)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram metricGram_symmetric)
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {l : TraceLift n} {s : TracePair n}
variable {H J O j t f : PTm n}

def restrictedProjection (l : TraceLift n) (s : TracePair n) (H J O j t f : PTm n) :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  let E := forms H (s.tests h) b e
  let Q := constraints l.A l.B l.C l.D E l.a b e l.m l.k
  let Z := hcatMat l.Y (zeroMat t l.k) t l.m l.k
  integerRect l.W j d ⋏ agrees (matMul l.G l.W t j d) Z Q t (l.a+e) d ⋏
    sameRestriction (metricGram H (l.image b) b d) (metricGram J l.W j d) Q (l.a+e) d ⋏
    agrees l.W (matMul O (l.image b) j b d) Q j (l.a+e) d

def restricted (l : TraceLift n) (s : TracePair n) (H J O j t f : PTm n) :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  let E := forms H (s.tests h) b e
  integerRect l.R e d ⋏ agrees (matMul E (l.image b) e b d) l.R l.kernel e l.a d ⋏
    l.restrictedProjection s H J O j t f

def recoverCorrections (l : TraceLift n) (s : TracePair n) (H J O j t f : PTm n) : Corrections n :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  let E := forms H (s.tests h) b e
  let Q := constraints l.A l.B l.C l.D E l.a b e l.m l.k
  let Z := hcatMat l.Y (zeroMat t l.k) t l.m l.k
  let M := matSub (metricGram H (l.image b) b d) (metricGram J l.W j d) d d
  ⟨adjustment (matMul E (l.image b) e b d) l.R l.kernel e l.a d,
    adjustment (matMul l.G l.W t j d) Z Q t (l.a+e) d,
    multiplier M Q (l.a+e) d,
    adjustment l.W (matMul O (l.image b) j b d) Q j (l.a+e) d⟩

theorem restrict_lift {c : Corrections n}
    (test : Γ ⊢[PRAAx] l.testEquation s H f c.test)
    (proj : Γ ⊢[PRAAx] l.projection s c H J O j t f) :
    Γ ⊢[PRAAx] l.restricted s H J O j t f := by
  dsimp only [projection,Cut.projection] at proj
  ipra_rcases proj as ⟨⟨iw,img,gram⟩,eq⟩
  exact .andI test.andE₁ (.andI (agreement_of_adjustment test.andE₂)
    (.andI iw (.andI (agreement_of_adjustment img)
      (.andI (RationalKernelGram.restrict gram) (agreement_of_adjustment eq)))))

theorem recover_lift (sh : Γ ⊢[PRAAx] symmetric H (s.v*(two*f)))
    (sj : Γ ⊢[PRAAx] symmetric J j)
    (ok : Γ ⊢[PRAAx] l.restricted s H J O j t f) :
    let c := l.recoverCorrections s H J O j t f
    Γ ⊢[PRAAx] l.testEquation s H f c.test ⋏ l.projection s c H J O j t f := by
  intro c
  dsimp only [restricted,restrictedProjection] at ok
  ipra_rcases ok as ⟨ir,test,iw,img,gram,eq⟩
  have metric := RationalKernelGram.extend (metricGram_symmetric _ _ _ _ sh)
    (metricGram_symmetric _ _ _ _ sj) gram
  exact .andI (.andI ir (adjust test))
    (.andI (.andI iw (.andI (adjust img) metric)) (adjust eq))

#print axioms restrict_lift
#print axioms recover_lift

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
