import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroGroup

/-! Translate a computed reciprocal bound through a sigma zero. In particular every translated punctured isolation disk comes with an explicit reciprocal height. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroReciprocal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelDeterminant (termF term detF det)
open TerminalVacuumJacobiSigmaKernelAddition (addition)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaPeakColumns (originCost columns)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open TerminalVacuumJacobiSigmaZeroShift (pivot)
open TerminalVacuumJacobiSigmaPeakSquare (square_zero)
open GaussianNameRingLaws (multiply_zero_left multiply_zero_right)
open TerminalVacuumJacobiSigmaZeroReflection (from_sum from_difference)
open TerminalVacuumJacobiSigmaLatticeIsolation (near zero_only zero_iff)
open TerminalVacuumJacobiSigmaLatticeDistance (atPoint)
open GaussianNameBounds (U U_positive)
open GaussianBoundedInverseApartness (anchor_apart)
open GaussianNameReciprocal (nameF nameData)
open GaussianNamedProductApartness (original_apart)
open TerminalVacuumJacobiSigmaPeakSection (squareCost square_apart)
open TerminalVacuumJacobiSigmaLatticeIsolation (anchor punctured)
open TerminalVacuumJacobiSigmaLatticeDistance (distance)
open private small from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recovery (f g h : PR 2) (x y z k : PTm n) :=
  let F := multiplyF h (nameF f)
  let I := multiplyData h (nameF f) z (nameData k x)
  GaussianBoundedInverseApartness.height g F y I (U F I)

theorem recover (f g h : PR 2) (x y z k : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y) (hz : Γ ⊢[PRAAx] pointCN h z)
    (eq : Γ ⊢[PRAAx] crossEquivalent (multiplyF g h) f (multiplyData g h y z) x)
    (ha : Γ ⊢[PRAAx] apart f k x) :
    Γ ⊢[PRAAx] apart g (recovery f g h x y z k) y := by
  have hi := name_fast f k x hx ha
  have hr := multiply_fast _ _ _ _ hz hi
  refine anchor_apart _ _ _ _ _ (U_positive _ _) hy hr (small _ _ hr) ?_
  have e := NameTactics.multiply_cross eq hi
  exact cross_trans _ _ _ _ _ _
    (cross_symm _ _ _ _ (GaussianNameRingLaws.multiply_associative _ _ _ _ _ _ hy hz hi))
    (cross_trans _ _ _ _ _ _ e (cross_trans _ _ _ _ _ _ (product_one f k x hx ha)
      (GaussianNameRingLaws.one_name_cross x y)))

def height (B d H k : PTm n) (a b r s : ZT n) :=
  recovery termF sigmaF sigmaF (term B d H (a-r) (b-s) r s) (sigma B d H a b)
    (sigma B d H (a-r-r) (b-s-s))
    (GaussianNamedProductApartness.height (squareCost k) (originCost B d H r s))

theorem transfer (B d H k : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s)
    (hw : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (a-r) (b-s))) :
    Γ ⊢[PRAAx] apart sigmaF (height B d H k a b r s) (sigma B d H a b) := by
  have x := square_name B d H (a-r) (b-s) hB hd
  have y := origin_name B d H r s hB hd
  have ap := original_apart _ _ _ _ _ _ x y (square_apart _ _ _ _ _ _ hB hd hw)
    (pivot B d H r s hB hd hz)
  have right := sigma_name B d H (a-r-r) (b-s-s) hB hd
  have e := NameTactics.multiply_cross
    (sigma_congr B d H a b (a-r+r) (b-s+s) hB hd (by ipra_lc) (by ipra_lc)) right
  have law := TerminalVacuumJacobiSigmaZeroShift.product B d H (a-r) (b-s) r s hB hd hz
  exact recover _ _ _ _ _ _ _ (multiply_fast _ _ _ _ x y) (sigma_name B d H a b hB hd) right
    (cross_trans _ _ _ _ _ _ e law) ap

theorem translated (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hH : Γ ⊢[PRAAx] le one H)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s)
    (nearby : Γ ⊢[PRAAx] near B d H (a-r) (b-s) u v)
    (step : Γ ⊢[PRAAx] le one (distance B (a-r) (b-s) u v)) :
    Γ ⊢[PRAAx] apart sigmaF (height B d H (anchor B d H (a-r) (b-s) u v) a b r s) (sigma B d H a b) :=
  transfer B d H _ a b r s hB hd hz (punctured B d H (a-r) (b-s) u v hB hd hH nearby step)

#print axioms recover
#print axioms transfer
#print axioms translated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroReciprocal
