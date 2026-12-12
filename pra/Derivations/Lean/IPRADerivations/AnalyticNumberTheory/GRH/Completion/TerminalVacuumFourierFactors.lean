import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierNamedSelection
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Families.GaussianNamedFiniteProductFamilyAlgebra

/-! The Fourier inversion selects one common index for the original
coefficient and vacuum sample, and proves each original factor
apart from zero at that retained index. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierFactors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_to_diagonal)
open GaussianNameRingLaws (constant_zero_cross constant_zero_multiply multiply_constant_zero)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyAlgebra (multiplyBody body_at)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded)
open TerminalVacuumFourierNamedSelection (precision select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_left (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] crossEquivalent f constantF x qzero) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) constantF (multiplyData f g x y) qzero := by
  have first := multiply_equivalent f constantF g g x qzero y y hf (constant_regular _) hg hg
    (cross_to_diagonal _ _ _ _ hz) (cross_to_diagonal _ _ _ _ (cross_refl _ _ hg))
  exact cross_trans _ _ _ _ _ _ first
    (cross_trans _ _ _ _ _ _ (constant_zero_multiply g y qzero) (cross_symm _ _ _ _ (constant_zero_cross qzero)))

private theorem zero_right (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] crossEquivalent g constantF y qzero) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) constantF (multiplyData f g x y) qzero := by
  have first := multiply_equivalent f f g constantF x x y qzero hf hf hg (constant_regular _)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hf)) (cross_to_diagonal _ _ _ _ hz)
  exact cross_trans _ _ _ _ _ _ first
    (cross_trans _ _ _ _ _ _ (multiply_constant_zero f x qzero) (cross_symm _ _ _ _ (constant_zero_cross qzero)))

/-- Read the chosen normalizing coefficient and matching vacuum sample
from their actual multiplication row in the original inversion. -/
theorem selected (f g : PR 2) (t u : PTm 2) (N x M : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N x)
    (inversion : Γ ⊢[PRAAx] crossEquivalent
      (GaussianNamedFiniteSumFamily.nameF (multiplyF f g) (multiplyBody f g t u))
      constantF (GaussianNamedFiniteSumFamily.data N x) (radiusPoint M one)) :
    let i := select (multiplyF f g) (multiplyBody f g t u) N x M
    let X := inst2 t i x
    let Y := inst2 u i x
    Γ ⊢[PRAAx] lt i N ⋏
      neg (bounded (ap2 (multiplyF f g) (precision N) (multiplyData f g X Y)) M (two*N)) ⋏
      neg (crossEquivalent f constantF X qzero) ⋏ neg (crossEquivalent g constantF Y qzero) := by
  intro i X Y
  have hit := TerminalVacuumFourierNamedSelection.selected (multiplyF f g) (multiplyBody f g t u) N x M hN hM inversion
  change Γ ⊢[PRAAx] lt i N ⋏ _ at hit
  have left := regular_at f t N x i hf hit.andE₁
  have right := regular_at g u N x i hg hit.andE₁
  have margin := hit.andE₂.andE₁
  have product := hit.andE₂.andE₂
  rw [body_at] at margin product
  exact .andI hit.andE₁ (.andI margin (.andI
    (.impI (.impE product.wk (zero_left f g X Y left.wk right.wk Prf.hyp0)))
    (.impI (.impE product.wk (zero_right f g X Y left.wk right.wk Prf.hyp0)))))

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierFactors
