import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoice

/-! # Order tests at the computed transformations of two candidate lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open OrbitMap (padded splitAction)

namespace FrameChoice

variable {D : Data n} {X Y : Lift n} {U V : OrbitMap n}
variable {W M R T p b s t h m k : PTm n}

def order (D : Data n) (X Y : Lift n) (U V : OrbitMap n) (W M R T p b s h m k : PTm n) :=
  let q := p+(b+p)
  let A := matSub Y.step X.step q q
  let B := matNeg A q q
  let G := formAt D X
  let H := formAt D Y
  U.classOrder V G H X.middle Y.middle D.mark M p b h D.width X.matrix Y.matrix A X.index Y.index ⋏
    V.classOrder U H G Y.middle X.middle D.mark M p b h D.width Y.matrix X.matrix B Y.index X.index ⋏
    U.termOrder V W G M R T s D.top D.mark D.width p b X.matrix Y.matrix A
      D.action X.action Y.action h X.index Y.index m k ⋏
    V.termOrder U W G M R T s D.top D.mark D.width p b Y.matrix X.matrix B
      D.action Y.action X.action h Y.index X.index k m

def tests (D : Data n) (X Y : Lift n) (U V : OrbitMap n) (W M R T p b s t h m k : PTm n) :=
  let q := p+(b+p)
  lt two M ⋏ definite D X b ⋏ reference D p b t ⋏
    admissible D X W M p b t h ⋏ admissible D Y W M p b t h ⋏
    respects D.action D.action U.matrix q h ⋏ respects D.action D.action V.matrix q h ⋏
    order D X Y U V W M R T p b s h m k

theorem common_lift
    (hm : Γ ⊢[PRAAx] lt two M)
    (ref : Γ ⊢[PRAAx] reference D p b t)
    (x : Γ ⊢[PRAAx] admissible D X W M p b t h)
    (y : Γ ⊢[PRAAx] admissible D Y W M p b t h)
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X.matrix Y.matrix D.columns t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] liftedPair (metric W p b) (metric (formAt D X) p b)
      (metric (formAt D Y) p b) X.matrix Y.matrix (matSub Y.step X.step q q) M q :=
  pair_of_frame (by ipra_le! with [hm]) f.andE₁.andE₁ x.andE₁ y.andE₁ ref.andE₁
    x.andE₂.andE₁ y.andE₂.andE₁ f.andE₂.andE₁ f.andE₂.andE₂

#print axioms common_lift

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
