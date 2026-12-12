import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTraceChange

/-! Use the calculated stacks on marked primes, with cofactor tests
on just the two original selected changes. The selector keeps the
independent lattice proof at every other prime. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes

open_ipra
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexEffective (request)
open TerminalIndexSplit (programs det cofactor tests_of_cofactors Tables inverse_at cost_at scalar)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (c : Changes) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def tablesAt (mask : PTm 2) :=
  programs s P τ h r (a.field r) mask (c.leftTable a r) (c.rightTable a r)
    c.selectedLeft (degree a) c.selectedRight (degree a)

def checks (p x Z W l b : PTm n) :=
  let f := atInput (a.field r) x
  let k := scalarAt r x
  let j := request s one τ h p x
  let d := inst2 (degree a) p x
  c.twistTests a r p x ⋏
  TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x)) k f.modulus f.degree
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x) f.rowCount f.columnCount f.entryDegree ⋏
  cofactor p f.modulus (det f k (inst2 c.selectedLeft p x) d) Z f.degree l j ⋏
  cofactor p f.modulus (det f k (inst2 c.selectedRight p x) d) W f.degree b j

theorem support (G V mask H : PTm 2) (p x Z W l b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (off : Γ ⊢[PRAAx] inst2 mask p x ≐ zero ⟶
      localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat G) (ZB.ofNat V)
        ((a.field r).A r) a.degree p x (inst2 H p x))
    (onPrime : Γ ⊢[PRAAx] neg (inst2 mask p x ≐ zero) ⟶ c.checks a s τ h r p x Z W l b) :
    Γ ⊢[PRAAx] (c.tablesAt a s P τ h r mask).support a s P τ h r (ZB.ofNat G) (ZB.ofNat V) H p x := by
  dsimp only [tablesAt,programs,Tables.support]
  rw [inverse_at,inverse_at,cost_at]
  refine .andI off (.impI ?_)
  have src : neg (inst2 mask p x ≐ zero) :: Γ ⊢[PRAAx] c.checks a s τ h r p x Z W l b := onPrime.wk.impE Prf.hyp0
  dsimp only [checks] at src
  ipra_rcases src as ⟨twists,cols,left,right⟩
  have f := c.identity_at a r p x hm.wk hr.wk twists
  exact tests_of_cofactors s P τ h r ((a.field r).auxiliary r) G V (atInput (a.field r) x) p x
    _ _ _ _ _ _ Z W l b hp.wk hm.wk cols f left right

#print axioms support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes
