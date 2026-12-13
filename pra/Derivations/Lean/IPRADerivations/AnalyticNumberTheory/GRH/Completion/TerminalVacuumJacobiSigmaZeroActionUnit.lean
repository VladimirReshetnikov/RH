import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroMultiplier

/-! A multiplier between two projective rows is unique and has an effective reciprocal. The chart for proving uniqueness is chosen at the source, the reciprocal chart at the destination. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroActionUnit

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def invertible (f : PR 2) (B d H R : PTm n) (a b x y : ZT n) :=
  let S := square B d H
  let C := kernel B d H (halfPoint B) o
  apart f (recovery kernelF f kernelF (S x y) R (S a b) (squareCost (here B d H x y))) R ⋎
    apart f (recovery kernelF f kernelF (C x y) R (C a b) (rowCost B d H (there B d H x y) x y)) R

theorem unit (f : PR 2) (B d H R : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] invertible f B d H R a b x y := by
  refine .orE (cover B d H x y hB hd) ?_ ?_
  · exact .orI₁ (recover _ _ _ _ _ _ _ (square_name B d H x y hB.wk hd.wk) h.andE₁.wk
      (square_name B d H a b hB.wk hd.wk) h.andE₂.andE₁.wk Prf.hyp0)
  · exact .orI₂ (recover _ _ _ _ _ _ _ (kernel_name B d H (halfPoint B) o x y hB.wk hd.wk)
      h.andE₁.wk (kernel_name B d H (halfPoint B) o a b hB.wk hd.wk) h.andE₂.andE₂.wk Prf.hyp0)

private theorem cancel (f g h : PR 2) (R Q x y k : PTm n)
    (hr : Γ ⊢[PRAAx] pointCN f R) (hq : Γ ⊢[PRAAx] pointCN g Q)
    (hx : Γ ⊢[PRAAx] pointCN h x) (hk : Γ ⊢[PRAAx] apart h k x)
    (r : Γ ⊢[PRAAx] carries f h R x y) (q : Γ ⊢[PRAAx] carries g h Q x y) :
    Γ ⊢[PRAAx] crossEquivalent f g R Q := by
  have hi := name_fast _ _ _ hx hk
  have u := product_one _ _ _ hx hk
  have e := NameTactics.multiply_cross (cross_trans _ _ _ _ _ _ r (cross_symm _ _ _ _ q)) hi
  refine cross_trans _ _ _ _ _ _ ?_ (cross_trans _ _ _ _ _ _ e ?_)
  · ipra_name_ring with [hr,hx,hi,u]
  · ipra_name_ring with [hq,hx,hi,u]

theorem unique (f g : PR 2) (B d H R Q : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y)
    (k : Γ ⊢[PRAAx] action g B d H Q a b x y) :
    Γ ⊢[PRAAx] crossEquivalent f g R Q := by
  refine .orE (cover B d H a b hB hd) ?_ ?_
  · exact cancel _ _ _ _ _ _ _ _ h.andE₁.wk k.andE₁.wk (square_name B d H a b hB.wk hd.wk)
      Prf.hyp0 h.andE₂.andE₁.wk k.andE₂.andE₁.wk
  · exact cancel _ _ _ _ _ _ _ _ h.andE₁.wk k.andE₁.wk
      (kernel_name B d H (halfPoint B) o a b hB.wk hd.wk) Prf.hyp0 h.andE₂.andE₂.wk k.andE₂.andE₂.wk

#print axioms unit
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroActionUnit
