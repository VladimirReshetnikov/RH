import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityChoices

/-! The same cutoff and outer clock work for all six entries. The resulting fixed-name error numerator depends only on the four points. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLimit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiNormalizedCofinal (inverseCap)
open TerminalVacuumJacobiSigmaParityRank (count)
open TerminalVacuumJacobiSigmaParityBudget (cutoff)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF)
open TerminalVacuumJacobiSigmaParityPaidTable (inner finitePair)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name square square_bound)
open TerminalVacuumJacobiSigmaParityBridge (depth precision errorCost comparison)
open TerminalVacuumJacobiSigmaParityBalance (prodF leftF balance relation left_name)
open TerminalVacuumJacobiSigmaParityScaled (rawCost scaled)
open TerminalVacuumJacobiSigmaParityTransferSix (total transfer)
open TerminalVacuumJacobiSigmaParityChoices (six finite_name finite_balance)
local notation "mulPair" => TerminalVacuumJacobiSigmaParityBalance.prod
local notation "addPairs" => TerminalVacuumJacobiSigmaParityBalance.lhs

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoffFloor (B d m : PTm n) (b s u w : ZT n) :=
  let D := depth B d m
  TerminalVacuumJacobiSigmaParityChoices.six (D b s) (D u w) (D s w) (D u b) (D b w) (D u s)

def priceFloor (B d T m : PTm n) (a b r s t u v w : ZT n) :=
  let P := precision B d T m
  TerminalVacuumJacobiSigmaParityChoices.six (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s)

def clockFloor (B d T m : PTm n) (a b r s t u v w : ZT n) :=
  let P := finitePair B d T
  priceFloor B d T m a b r s t u v w+(rawCost rectangleF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s)+m)

def envelope (B d : PTm n) (a b r s t u v w : ZT n) :=
  let P := fixed B d
  let F := errorCost B d
  TerminalVacuumJacobiSigmaParityTransferSix.total fixedF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s)
    (F a b r s) (F t u v w) (F r s v w) (F t u a b) (F a b v w) (F t u r s) (inverseCap d*inverseCap d)

theorem estimate (B d T m j : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] le (cutoffFloor B d m b s u w) T)
    (hj : Γ ⊢[PRAAx] le (clockFloor B d T m a b r s t u v w) j) :
    let F := fixed B d
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (leftF fixedF) m (addPairs fixedF (F a b r s) (F t u v w) (F r s v w) (F t u a b)))
      (ap2 (TerminalVacuumJacobiSigmaParityBalance.prodF fixedF) m (mulPair fixedF (F a b v w) (F t u r s)))
      (envelope B d a b r s t u v w) (unit m) := by
  intro F
  let P := finitePair B d T
  have pr : Γ ⊢[PRAAx] le (priceFloor B d T m a b r s t u v w) j := le_trans (le_add_right _ _) hj
  have time : Γ ⊢[PRAAx] le (rawCost rectangleF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s)+m) j :=
    le_trans (le_add_left _ _) hj
  ipra_obtain ⟨h1,h2,h3,h4,h5,h6⟩ := TerminalVacuumJacobiSigmaParityChoices.cover _ _ _ _ _ _ T ht
  ipra_obtain ⟨k1,k2,k3,k4,k5,k6⟩ := TerminalVacuumJacobiSigmaParityChoices.cover _ _ _ _ _ _ j pr
  have reserve := square_bound B d T m (inner T j) hd (le_trans (le_add_left _ _) h1)
  have p (x y z i : ZT n) := finite_name B d T x y z i hB hd
  have eq := scaled rectangleF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s) _ _ m j
    (p a b r s) (p t u v w) (p r s v w)
    (p t u a b) (p a b v w) (p t u r s)
    (finite_balance B d T a b r s t u v w hB hd) reserve time
  have q (x y z i : ZT n) := fixed_name B d x y z i hB hd
  exact TerminalVacuumJacobiSigmaParityTransferSix.transfer fixedF (F a b r s) (F t u v w) (F r s v w) (F t u a b) (F a b v w) (F t u r s)
    _ _ _ _ _ _ _ _ _ _ _ _ _ m
    (q a b r s) (q t u v w) (q r s v w)
    (q t u a b) (q a b v w) (q t u r s)
    (comparison B d T m j a b r s hB hd h1 k1)
    (comparison B d T m j t u v w hB hd h2 k2)
    (comparison B d T m j r s v w hB hd h3 k3)
    (comparison B d T m j t u a b hB hd h4 k4)
    (comparison B d T m j a b v w hB hd h5 k5)
    (comparison B d T m j t u r s hB hd h6 k6) eq

#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLimit
