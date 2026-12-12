import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTables

/-! A prime-dependent list of two changed blocks, two inverse
determinants and two signed costs. Keep the general lattice proof
on the complementary set of primes. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (select_zero select_one)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt subst_localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput basis basis_at)

structure Tables where
  mask : PTm 2
  left : PTm 2
  right : PTm 2
  inverseLeft : PTm 2
  inverseRight : PTm 2
  lossLeft : ZB
  lossRight : ZB

namespace Tables

variable {n : ℕ} {Γ : List (Fm PTm n)} (w : Tables)
  (a : Data 1) (s : SourceData) (P τ h r : PTm 1) (G V : ZB) (B : PTm 2)

def support (p x : PTm n) :=
  let c := a.field r
  let active := inst2 w.mask p x
  (active ≐ zero ⟶ localAt s P τ h r (c.auxiliary r) G V (c.A r) c.degree p x (inst2 B p x)) ⋏
    (neg (active ≐ zero) ⟶ tests s P τ h r (c.auxiliary r) G V (atInput c x) p x
      (inst2 w.left p x) (inst2 w.right p x) (inst2 w.inverseLeft p x) (inst2 w.inverseRight p x)
      (w.lossLeft.val p x) (w.lossRight.val p x))

theorem choose (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] w.support a s P τ h r G V B p x) :
    let c := a.field r
    Γ ⊢[PRAAx] localAt s P τ h r (c.auxiliary r) G V (c.A r) c.degree p x (inst2 (basis a w.mask B) p x) := by
  intro c
  rw [basis_at]
  ipra_rcases eq_or_ne (inst2 w.mask p x) zero as off | marked with *
  · ipra_rw [select_one _ _ _ (eqb_of_eq off)] using [subst_localAt]
    exact src.andE₁.impE off
  · ipra_rw [select_zero _ _ _ (eqb_of_ne marked)] using [subst_localAt]
    exact at_prime s P τ h r G V c p x (inst2 w.left p x) (inst2 w.right p x)
      (inst2 w.inverseLeft p x) (inst2 w.inverseRight p x) (w.lossLeft.val p x)
      (w.lossRight.val p x) hp hm hr (src.andE₂.impE marked)

#print axioms choose

end Tables
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
