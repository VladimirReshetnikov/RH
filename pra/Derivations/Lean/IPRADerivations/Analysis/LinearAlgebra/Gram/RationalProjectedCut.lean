import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalExceptionalCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonLattice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonPrefix

/-! # Discriminant estimates for a projected cut

The two identities defining a projection hold modulo the original
lift equations and the test rows. On the common block both vanish.
This gives the required image condition and equality of Gram matrices
without choosing coordinates for that block. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matAdd)
open RationalCommonIndex (projected_bound)
open RationalExceptionalImage (certificate)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalKernelGram (kernel_gram)
open RationalLevelColumns (level)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalProjectedLevel (constraints vanishing projected)
open RationalSelectedTests (forms values testBound)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b m D I τ T M N f E R U V P e : PTm n}
variable {A B C F Y Z J G S X K L a h k j t : PTm n}

def projection (A B C F H J W G S X K L a b e h k j t : PTm n) :=
  let Q := constraints A B C F W a b e h k
  let d := h+k
  integerRect X j d ⋏
  matEq (matMul G X t j d) (matAdd (hcatMat S (zeroMat t k) t h k)
    (matMul K Q t (a+e) d) t d) t d ⋏
  matEq (metricGram H (hcatMat C F b h k) b d)
    (matAdd (metricGram J X j d) (matAdd (matMul (transpose Q (a+e) d) L d (a+e) d)
      (matMul (transpose L (a+e) d) Q d (a+e) d) d d) d d) d d

def projectedColumns (c : Cut n) (X Y Z h k j m M : PTm n) :=
  let W := vcatMat (scaleMat (natCode M) (c.commonPart Y h m) h c.p) (c.commonPart Z k m) h k c.p
  matMul X W j (h+k) c.p

def projectedBasis (c : Cut n) (X Y Z G S h k j t m M : PTm n) :=
  RationalImageIntersection.basis (c.projectedColumns X Y Z h k j m M) G S j t h c.p M

def imageData (c : Cut n) (H J G S W Q b h j t M : PTm n) :=
  integerRect W j c.p ⋏ integerRect Q h c.p ⋏
  matEq (metricGram H c.common b c.p) (metricGram J W j c.p) c.p c.p ⋏
  matEq (matMul G W t j c.p) (scaleMat (natCode M) (matMul S Q t h c.p) t c.p) t c.p

theorem image_data (c : Cut n) {T : PTm n}
    (tw : Γ ⊢[PRAAx] matEq (matMul T c.common e b c.p) (zeroMat e c.p) e c.p)
    (src : Γ ⊢[PRAAx] level A B C F (c.basis b m) Y Z a b h k (c.width+m) M)
    (proj : Γ ⊢[PRAAx] projection A B C F H J T G S X K L a b e h k j t) :
    Γ ⊢[PRAAx] c.imageData H J G S (c.projectedColumns X Y Z h k j m M)
      (c.commonPart Y h m) b h j t M := by
  have lv := c.common_level src
  have img := projected lv tw proj.andE₁ proj.andE₂.andE₁
  have ker := vanishing lv.andE₂.andE₂ tw
  have gram := kernel_gram lv.andE₂.andE₂.andE₂ ker proj.andE₂.andE₂
  exact .andI img.andE₁ (.andI lv.andE₁ (.andI gram img.andE₂))

theorem projected_estimates (c : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (data : Γ ⊢[PRAAx] c.prepared P H U V (forms H E b e) b e m τ M f)
    (hn : Γ ⊢[PRAAx] le one N)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e c.q N f c.term c.minor)
    (minor : Γ ⊢[PRAAx] certificate (values H E c.extra b e c.q) R e c.q)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] level A B C F (c.basis b m) Y Z a b h k (c.width+m) M)
    (proj : Γ ⊢[PRAAx] projection A B C F H J (forms H E b e) G S X K L a b e h k j t)
    (low : let W := c.projectedBasis X Y Z G S h k j t m M
      Γ ⊢[PRAAx] le (D*denominatorOf (disc J W j c.p)) (pw I two*magnitude (disc J W j c.p))) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  refine c.from_selected hb sh ph hd hi scale data ?_ hn budget minor
  unfold prepared at data
  ipra_rcases data as ⟨_,_,_,_,tw,inv,_⟩
  have img := c.image_data tw src proj
  exact projected_bound sh ph (c.first_inverse inv) img.andE₂.andE₂.andE₁ hm img.andE₁
    img.andE₂.andE₁ img.andE₂.andE₂.andE₂ low

#print axioms projected_estimates

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
