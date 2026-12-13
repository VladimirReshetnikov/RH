import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakUndo
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

/-! On every mesh the two half-period translates of sigma cover each other with explicit reciprocal heights. -/

set_option autoImplicit false
set_option maxHeartbeats 110000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakEither

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open GaussianBoundedInverseApartness (height)
open GaussianNameBounds (U)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakApart (hit)
open TerminalVacuumJacobiSigmaPeakUndo (undoF undo undo_name undo_unit)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open private transport from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (B d H : PTm n) (a b x : ZT n) :=
  let y := undo B d H x b
  height sigmaF undoF (sigma B d H a b) y (U undoF y)

theorem transfer (B d H : PTm n) (a b x : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] hit (two*B) d (halfAddress B x) b)
    (hx : Γ ⊢[PRAAx] ZT.eq a x) :
    Γ ⊢[PRAAx] apart sigmaF (cost B d H a b x) (sigma B d H a b) :=
  transport sigmaF undoF (sigma B d H a b) (sigma B d H x b) (undo B d H x b) (sigma_name B d H a b hB hd) (sigma_name B d H x b hB hd)
    (undo_name B d H x b hB hd ht) (sigma_congr B d H a b x b hB hd hx (by ipra_lc))
    (undo_unit B d H x b hB hd ht)

def here (B d H : PTm n) (a b : ZT n) :=
  cost B d H a b (halfAddress B (a+halfPoint B))
def there (B d H : PTm n) (a b : ZT n) :=
  cost B d H (a+halfPoint B) b (a+halfPoint B)

theorem either (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart sigmaF (here B d H a b) (sigma B d H a b) ⋎
      apart sigmaF (there B d H a b) (sigma B d H (a+halfPoint B) b) := by
  let x := a+halfPoint B
  have hx : Γ ⊢[PRAAx] ZT.eq x x := by ipra_lc
  have ha : Γ ⊢[PRAAx] ZT.eq a (halfAddress B x) := by ipra_lc [halfAddress,x,halfPoint]
  refine .orE (TerminalVacuumJacobiSigmaPeakApart.either B d (halfAddress B x) b hB hd) ?_ ?_
  · let Δ := hit (two*B) d (halfAddress B x) b :: Γ
    have th := transfer B d H x b x (Γ := Δ) hB.wk hd.wk Prf.hyp0 hx.wk
    exact .orI₂ th
  · let Δ := hit (two*B) d (halfAddress B (halfAddress B x)) b :: Γ
    have th := transfer B d H a b (halfAddress B x) (Γ := Δ) hB.wk hd.wk Prf.hyp0 ha.wk
    exact .orI₁ th

#print axioms transfer
#print axioms either

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakEither
