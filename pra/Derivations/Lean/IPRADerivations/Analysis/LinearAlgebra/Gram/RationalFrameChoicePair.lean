import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceData

/-! # Recover the term indices from factored lifts and individual data -/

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

theorem index_eq
    (ok : Γ ⊢[PRAAx] tests D X Y U V W M R T p b s t h m k)
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X.matrix Y.matrix D.columns t) :
    Γ ⊢[PRAAx] m ≐ k := by
  dsimp only [tests] at ok
  ipra_rcases ok as ⟨hm,defn,ref,x,y,lu,lv,ord⟩
  have pair := common_lift hm ref x y f
  dsimp only [order] at ord
  ipra_rcases ord as ⟨left,right,first,second⟩
  have hy := y.andE₁
  exact OrbitMap.term_index defn.andE₁ defn.andE₂.andE₁ defn.andE₂.andE₂ hm u v lu lv
    x.andE₂.andE₂.andE₁ y.andE₂.andE₂.andE₁ pair f x.andE₂.andE₂.andE₂ y.andE₂.andE₂.andE₂
    ref.andE₂ hy.andE₁ hy.andE₂.andE₁ hy.andE₂.andE₂.andE₁ (same_form D X Y) left right first second

#print axioms index_eq

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
