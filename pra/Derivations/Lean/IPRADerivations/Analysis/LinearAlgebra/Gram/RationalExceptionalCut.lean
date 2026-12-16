import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingValues

/-! # Exceptional discriminant estimate from the original test family

The input tests may be redundant. Select a square minor on the
exceptional columns and carry the appropriate determinant bound
to those tests before orthogonal projection. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalExceptionalImage (certificate)
open RationalGramFactors (disc)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms values valid testBound)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b m D I τ T M N f F W A B E R U V P e : PTm n}

theorem from_selected_at (c : Cut n) {z : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (data : Γ ⊢[PRAAx] c.prepared P H U V (forms H E b e) b e m τ M f)
    (common : Γ ⊢[PRAAx] le (D*denominatorOf (disc H c.common b c.p))
      (pw I two*magnitude (disc H c.common b c.p)))
    (hn : Γ ⊢[PRAAx] le one N)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e c.q N f c.term c.minor)
    (minor : Γ ⊢[PRAAx] certificate (values H E c.extra b e c.q) R e c.q)
    (low : Γ ⊢[PRAAx] le z (magnitude (determinant
      (RationalExceptionalImage.minor (values H E c.extra b e c.q) R e c.q) c.q))) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f z := by
  unfold prepared at data
  ipra_rcases data as ⟨_,_,_,_,orth,inv,total⟩
  have selected := RationalSelectedTests.restrict (C := c.common) (p := c.p) orth budget minor
  dsimp only at selected
  unfold valid at selected
  ipra_rcases selected as ⟨kill,ir,nr,pair,tests⟩
  exact combine c hb sh ph hd hi scale inv common kill ir nr low pair hn tests total

theorem from_selected (c : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (data : Γ ⊢[PRAAx] c.prepared P H U V (forms H E b e) b e m τ M f)
    (common : Γ ⊢[PRAAx] le (D*denominatorOf (disc H c.common b c.p))
      (pw I two*magnitude (disc H c.common b c.p)))
    (hn : Γ ⊢[PRAAx] le one N)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e c.q N f c.term c.minor)
    (minor : Γ ⊢[PRAAx] certificate (values H E c.extra b e c.q) R e c.q) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  exact c.from_selected_at hb sh ph hd hi scale data common hn budget minor
    minor.andE₂.andE₂.andE₁

theorem selected_estimates (c : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (data : Γ ⊢[PRAAx] c.prepared P H U V (forms H E b e) b e m τ M f)
    (fx : Γ ⊢[PRAAx] matEq c.common (matMul F B b c.p c.p) b c.p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b c.p c.p) b c.p)
    (ia : Γ ⊢[PRAAx] integerMatrix A c.p)
    (ib : Γ ⊢[PRAAx] integerMatrix B c.p)
    (idx : Γ ⊢[PRAAx] magnitude (determinant A c.p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b c.p)) (magnitude (disc H W b c.p)))
    (hn : Γ ⊢[PRAAx] le one N)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e c.q N f c.term c.minor)
    (minor : Γ ⊢[PRAAx] certificate (values H E c.extra b e c.q) R e c.q) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  have inv := data.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact c.from_selected hb sh ph hd hi scale data
    (c.common_estimate inv fx fw ia ib idx low) hn budget minor

#print axioms selected_estimates

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
