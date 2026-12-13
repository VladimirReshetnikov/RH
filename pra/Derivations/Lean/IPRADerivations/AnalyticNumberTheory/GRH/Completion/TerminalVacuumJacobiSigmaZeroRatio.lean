import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroProjective

/-! Recover a named projective multiplier at an apart coordinate. The identities permit either order of factors and either orientation of the alternating kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroRatio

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
open GaussianNameArithmetic (addF addData)
open GaussianNameRingLaws (multiply_zero_right multiply_zero_left)
open TerminalVacuumJacobiSigmaKernelFour (balance_law)
open TerminalVacuumJacobiSigmaKernel (right_zero)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
local notation "o" => ZT.ofNat zero
local notation "KF" => multiplyF kernelF kernelF
local notation "kp" => multiplyData kernelF kernelF
open GaussianNameReciprocal (nameF nameData)
open GaussianNameRingLaws (negativeF negativeData multiply_commutative)
open TerminalVacuumJacobiSigmaZeroProjective (proportional)
open TerminalVacuumJacobiSigmaPeakSection (squareCost rowCost)
open TerminalVacuumJacobiSigmaPeakEither (here there)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratioF (f : PR 2) := multiplyF f (nameF f)
def ratio (f : PR 2) (k x y : PTm n) :=
  multiplyData f (nameF f) y (nameData k x)

def carries (f g : PR 2) (R x y : PTm n) :=
  crossEquivalent (multiplyF f g) g (multiplyData f g R x) y

theorem regular (f : PR 2) (k x y : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN f y)
    (hk : Γ ⊢[PRAAx] apart f k x) :
    Γ ⊢[PRAAx] pointCN (ratioF f) (ratio f k x y) :=
  multiply_fast _ _ _ _ hy (name_fast _ _ _ hx hk)

theorem solve (f : PR 2) (k x y a b : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN f y)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hk : Γ ⊢[PRAAx] apart f k x)
    (eq : Γ ⊢[PRAAx] crossEquivalent (multiplyF f f) (multiplyF f f)
      (multiplyData f f x b) (multiplyData f f y a)) :
    Γ ⊢[PRAAx] carries (ratioF f) f (ratio f k x y) a b := by
  have hi := name_fast _ _ _ hx hk
  have mid := NameTactics.multiply_cross (cross_symm _ _ _ _ eq) hi
  unfold carries
  refine cross_trans _ _ _ _ _ _ ?_ (cross_trans _ _ _ _ _ _ mid ?_)
  · ipra_name_ring with [ha,hy,hi] using [ratioF,ratio]
  · ipra_name_ring with [hx,hb,hi,product_one _ _ _ hx hk]

theorem solve_right (f : PR 2) (k x y a b : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN f y)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hk : Γ ⊢[PRAAx] apart f k x)
    (eq : Γ ⊢[PRAAx] crossEquivalent (multiplyF f f) (multiplyF f f)
      (multiplyData f f a y) (multiplyData f f b x)) :
    Γ ⊢[PRAAx] carries (ratioF f) f (ratio f k x y) a b :=
  solve _ _ _ _ _ _ hx hy ha hb hk
    (cross_trans _ _ _ _ _ _ (multiply_commutative _ _ _ _ hx hb)
      (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ eq) (multiply_commutative _ _ _ _ ha hy)))

theorem reverse (f g : PR 2) (R a b x y : PTm n)
    (hr : Γ ⊢[PRAAx] pointCN f R)
    (ha : Γ ⊢[PRAAx] pointCN g a) (hb : Γ ⊢[PRAAx] pointCN g b)
    (hx : Γ ⊢[PRAAx] crossEquivalent g (negativeF g) x (negativeData a))
    (hy : Γ ⊢[PRAAx] crossEquivalent g (negativeF g) y (negativeData b))
    (eq : Γ ⊢[PRAAx] carries f g R a b) :
    Γ ⊢[PRAAx] carries f g R x y := by
  unfold carries at eq ⊢
  have rev := cross_symm _ _ _ _ eq
  ipra_name_ring with [hr,ha,hb,hx,hy,rev]

#print axioms regular
#print axioms solve
#print axioms solve_right
#print axioms reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroRatio
