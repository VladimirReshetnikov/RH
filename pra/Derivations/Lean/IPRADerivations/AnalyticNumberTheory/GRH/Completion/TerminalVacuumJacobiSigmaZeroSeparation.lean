import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeZero

/-! A certified Gaussian reciprocal excludes equality with the
zero name. The separation argument only needs one fixed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (zeroCode normSq_zero)
open GaussianBoundedInverseApartness (lower_near_one)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at cross_symm cross_trans)
open GaussianNameReciprocal (apart nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF zeroF one_at zero_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qzero zero_represents)
open GaussianRationalLowerBounds (lower_to_cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_ne_one (z x : PTm n) : Γ ⊢[PRAAx] neg (crossEquivalent zeroF oneF z x) := by
  refine .impI ?_
  let Δ := crossEquivalent zeroF oneF z x :: Γ
  let p : PTm n := num 4
  have near := cross_diagonal_at p (f := zeroF) (g := oneF) (x := z) (y := x) (Γ := Δ) Prf.hyp0
  have cap : Δ ⊢[PRAAx] le (two*two) (one*unit p) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (by unfold p; ipra_le!) (RationalClosure.succ_le_two_pow p))
  have low := lower_near_one qzero (distance_radius_mono _ _ _ _ _ _ (unit_positive p)
    Common.one_le_two cap (distance_congr (zero_at p z) (one_at p x) (.eqRefl _) (.eqRefl _) near))
  have cleared := lower_to_cleared qzero zeroCode one one two (le_refl _) Common.one_le_two
    (zero_represents one) low
  have bad : Δ ⊢[PRAAx] le one zero :=
    le_congr (by ipra_ring) ((congrMul (.eqRefl _) normSq_zero).eqTrans (mul_zero _)) cleared
  exact succ_ne_zero (le_antisymm bad (zero_le _))

private theorem product_zero (f : PR 2) (k x z : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (ha : Γ ⊢[PRAAx] apart f k x)
    (hz : Γ ⊢[PRAAx] crossEquivalent f zeroF x z) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f (nameF f)) zeroF
      (multiplyData f (nameF f) x (nameData k x)) z := by
  ipra_name_ring with [hf,hz,name_fast f k x hf ha]

theorem excludes_zero (f : PR 2) (k x z : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (ha : Γ ⊢[PRAAx] apart f k x) :
    Γ ⊢[PRAAx] neg (crossEquivalent f zeroF x z) := by
  refine .impI ?_
  have hz := product_zero f k x z hf.wk ha.wk (Γ := crossEquivalent f zeroF x z :: Γ) Prf.hyp0
  exact (zero_ne_one z x).impE
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ hz) (product_one f k x hf.wk ha.wk))

#print axioms zero_ne_one
#print axioms excludes_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroSeparation
