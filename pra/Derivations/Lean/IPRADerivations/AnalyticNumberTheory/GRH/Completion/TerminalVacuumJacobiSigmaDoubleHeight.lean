import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDoubleFactor

/-! An apartness test remains true at every strictly larger height. Thus two finite tests can be merged without choosing a branch. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameReciprocal (apart anchor R)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower_from_representation lower_to_cleared)
open GaussianNamedProductApartness (late_lower height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem later (f : PR 2) (x a b : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (ha : Γ ⊢[PRAAx] apart f a x)
    (hab : Γ ⊢[PRAAx] le (succ a) b) :
    Γ ⊢[PRAAx] apart f b x := by
  let q := ap2 f (anchor b) x
  have ht := add_le_add_right two (le_trans (le_succ_self a) hab)
  have hl := late_lower f a x (anchor b) hf ha ht
  have hc := lower_to_cleared q (rawGaussian q) (rawDen q) one (R a) (raw_den_positive q)
    (unit_positive (succ a)) (raw_represents q) hl
  have hu := unit_monotone hab
  exact lower_from_representation q (rawGaussian q) (rawDen q) one (unit b) (raw_den_positive q)
    (unit_positive b) (raw_represents q) (le_trans hc (mul_le_mul_right _ (Common.mul_le_mul hu hu)))

theorem merge (f : PR 2) (x a b : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (h : Γ ⊢[PRAAx] apart f a x ⋎ apart f b x) :
    Γ ⊢[PRAAx] apart f (height a b) x :=
  .orE h (later f x a _ hf.wk Prf.hyp0 (le_add_right _ _))
    (later f x b _ hf.wk Prf.hyp0 (le_add_left _ _))

#print axioms later
#print axioms merge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleHeight
