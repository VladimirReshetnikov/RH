import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroActionUnit

/-! Gaussian multipliers compose along chains of projective points. Uniqueness gives the cocycle law and the inverse law independently of which reciprocal charts were used. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroActionComposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (oneF multiply_associative)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaZeroRatio (ratioF ratio carries)
open TerminalVacuumJacobiSigmaPeakSection (squareCost rowCost cover)
open TerminalVacuumJacobiSigmaPeakEither (here there)
open TerminalVacuumJacobiSigmaZeroReciprocal (recovery recover)
local notation "o" => ZT.ofNat zero
open GaussianNameRingLaws (one_fast)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (f g h : PR 2) (R Q x y z : PTm n)
    (hr : Γ ⊢[PRAAx] pointCN f R) (hq : Γ ⊢[PRAAx] pointCN g Q)
    (hx : Γ ⊢[PRAAx] pointCN h x)
    (r : Γ ⊢[PRAAx] carries f h R x y) (q : Γ ⊢[PRAAx] carries g h Q y z) :
    Γ ⊢[PRAAx] carries (multiplyF g f) h (multiplyData g f Q R) x z :=
  cross_trans _ _ _ _ _ _ (multiply_associative _ _ _ _ _ _ hq hr hx)
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross hq r) q)

theorem identity (B d H W : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] action oneF B d H W a b a b :=
  .andI (one_fast _) (.andI
    (NameTactics.multiply_one_left_any (square_name B d H a b hB hd))
    (NameTactics.multiply_one_left_any (kernel_name B d H (halfPoint B) o a b hB hd)))

theorem compose (f g : PR 2) (B d H R Q : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y)
    (k : Γ ⊢[PRAAx] action g B d H Q x y u v) :
    Γ ⊢[PRAAx] action (multiplyF g f) B d H (multiplyData g f Q R) a b u v :=
  .andI (multiply_fast _ _ _ _ k.andE₁ h.andE₁) (.andI
    (step _ _ _ _ _ _ _ _ h.andE₁ k.andE₁ (square_name B d H a b hB hd) h.andE₂.andE₁ k.andE₂.andE₁)
    (step _ _ _ _ _ _ _ _ h.andE₁ k.andE₁ (kernel_name B d H (halfPoint B) o a b hB hd)
      h.andE₂.andE₂ k.andE₂.andE₂))

theorem cocycle (f g l : PR 2) (B d H R Q W : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y)
    (k : Γ ⊢[PRAAx] action g B d H Q x y u v)
    (m : Γ ⊢[PRAAx] action l B d H W a b u v) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF g f) l (multiplyData g f Q R) W :=
  TerminalVacuumJacobiSigmaZeroActionUnit.unique _ _ _ _ _ _ _ _ _ _ _ hB hd
    (compose _ _ _ _ _ _ _ _ _ _ _ _ _ hB hd h k) m

theorem inverse (f g : PR 2) (B d H R Q W : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y)
    (k : Γ ⊢[PRAAx] action g B d H Q x y a b) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF g f) oneF (multiplyData g f Q R) W :=
  cocycle f g oneF B d H R Q W a b x y a b hB hd h k (identity B d H W a b hB hd)

#print axioms identity
#print axioms compose
#print axioms cocycle
#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroActionComposition
