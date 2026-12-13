import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelColumns

/-! Two-point interpolation with arbitrary Gaussian coefficient
names. Evaluating the actual linear combination recovers each
coefficient, so these two columns are linearly independent. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelInterpolate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name
  origin_at_origin origin_at_half half_at_origin half_at_half)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def linearF (f g : PR 2) := addF (multiplyF f columnF) (multiplyF g columnF)
def linear (f g : PR 2) (x y B d H : PTm n) (a b : ZT n) :=
  addData (multiplyData f columnF x (originColumn B d H a b))
    (multiplyData g columnF y (halfColumn B d H a b))

theorem linear_name (f g : PR 2) (x y B d H : PTm n) (a b : ZT n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN (linearF f g) (linear f g x y B d H a b) :=
  add_fast _ _ _ _ (multiply_fast _ _ _ _ hx (origin_name _ _ _ _ _ hB hd))
    (multiply_fast _ _ _ _ hy (half_name _ _ _ _ _ hB hd))

theorem at_origin (f g : PR 2) (x y B d H : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (linearF f g) f (linear f g x y B d H o o) x := by
  ipra_name_ring with [hx,hy,origin_at_origin B d H x hB hd,half_at_origin B d H y hB hd]
    using [linearF,linear]

theorem at_half (f g : PR 2) (x y B d H : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (linearF f g) g (linear f g x y B d H (halfPoint B) o) y := by
  ipra_name_ring with [hx,hy,origin_at_half B d H x hB hd,half_at_half B d H y hB hd]
    using [linearF,linear]

theorem independent (f g : PR 2) (x y B d H : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (atO : Γ ⊢[PRAAx] crossEquivalent (linearF f g) zeroF (linear f g x y B d H o o) zero)
    (atT : Γ ⊢[PRAAx] crossEquivalent (linearF f g) zeroF (linear f g x y B d H (halfPoint B) o) zero) :
    Γ ⊢[PRAAx] crossEquivalent f zeroF x zero ⋏ crossEquivalent g zeroF y zero :=
  .andI (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (at_origin _ _ _ _ _ _ _ hx hy hB hd)) atO)
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (at_half _ _ _ _ _ _ _ hx hy hB hd)) atT)

#print axioms linear_name
#print axioms at_origin
#print axioms at_half
#print axioms independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelInterpolate
