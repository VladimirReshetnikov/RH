import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianNamedProductApartness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

/-! Extract a reciprocal for the right factor when a signed product equals an apart name. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakDivision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF zeroF)
open GaussianBoundedInverseApartness (height anchor_apart)
open GaussianNameBounds (U U_positive)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open private small from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseF (f g : PR 2) := negativeF (multiplyF g (nameF f))
def inverse (f g : PR 2) (x y k : PTm n) :=
  negativeData (multiplyData g (nameF f) y (nameData k x))
def cost (f g h : PR 2) (x y z k : PTm n) :=
  let r := inverse f g x y k
  height h (inverseF f g) z r (U (inverseF f g) r)

theorem extract (f g h : PR 2) (x y z k : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y) (hz : Γ ⊢[PRAAx] pointCN h z)
    (eq : Γ ⊢[PRAAx] crossEquivalent f (negativeF (multiplyF g h)) x
      (negativeData (multiplyData g h y z)))
    (ha : Γ ⊢[PRAAx] apart f k x) :
    Γ ⊢[PRAAx] apart h (cost f g h x y z k) z := by
  have hi := name_fast f k x hx ha
  have hr : Γ ⊢[PRAAx] pointCN (inverseF f g) (inverse f g x y k) :=
    negative_fast _ _ (multiply_fast _ _ _ _ hy hi)
  refine anchor_apart _ _ _ _ _ (U_positive _ _) hz hr (small _ _ hr) ?_
  ipra_name_ring with [hx,hy,hz,hi,cross_symm _ _ _ _ eq,product_one f k x hx ha]
    using [inverseF,inverse]

#print axioms extract

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakDivision
