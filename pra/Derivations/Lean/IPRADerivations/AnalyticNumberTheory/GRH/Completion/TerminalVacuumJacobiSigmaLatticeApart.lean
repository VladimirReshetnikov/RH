import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeInverse

/-! Turn the explicit translated inverse into an apartness bound
for the original reciprocal program. The bound works for every
signed presentation of the destination. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeApart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (height anchor_apart)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianExponentialSmallPerturbation (smallSamples)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_to_diagonal cross_trans)
open GaussianNameRingLaws (oneF one_name_cross)
open GaussianNameBounds (U U_positive sample_bound subst_U)
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaLatticeInverse (inverseF inverse inverse_name inverse_correct target)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem small (f : PR 2) (x : PTm n) (hx : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] smallSamples f x (U f x) one := by
  unfold smallSamples
  ipra_enter with [hx] using [subst_U,subst_pointCN]
  ipra_scope j sh Δ
  exact sample_bound f (sh x) j hx

private theorem transport (f g : PR 2) (x z y : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hz : Γ ⊢[PRAAx] pointCN f z) (hy : Γ ⊢[PRAAx] pointCN g y)
    (same : Γ ⊢[PRAAx] crossEquivalent f f x z)
    (inv : Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) oneF (multiplyData f g z y) z) :
    Γ ⊢[PRAAx] apart f (height f g x y (U g y)) x := by
  have prod := multiply_equivalent f f g g x z y y hx hz hy hy
    (cross_to_diagonal _ _ _ _ same) (cross_to_diagonal _ _ _ _ (cross_refl _ _ hy))
  exact anchor_apart f g x y (U g y) (U_positive _ _) hx hy (small _ _ hy)
    (cross_trans _ _ _ _ _ _ prod (cross_trans _ _ _ _ _ _ inv (one_name_cross z x)))

def cost (x y : PTm n) := height sigmaF inverseF x y (U inverseF y)

theorem transfer (B d H k : PTm n) (a b u v r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H a b))
    (er : Γ ⊢[PRAAx] ZT.eq r (displace (two*B) a u))
    (es : Γ ⊢[PRAAx] ZT.eq s (displace (two*B) b v)) :
    let x := sigma B d H r s
    let y := inverse B d H k a b u v
    Γ ⊢[PRAAx] apart sigmaF (cost x y) x := by
  intro x y
  have hx := sigma_name B d H r s hB hd
  have hy := inverse_name B d H k a b u v hB hd ha
  have same := sigma_congr B d H r s _ _ hB hd er es
  have inv := inverse_correct B d H k a b u v hB hd ha
  have hz := sigma_name B d H (displace (two*B) a u) (displace (two*B) b v) hB hd
  exact transport sigmaF inverseF x (target B d H a b u v) y hx hz hy same inv

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeApart
