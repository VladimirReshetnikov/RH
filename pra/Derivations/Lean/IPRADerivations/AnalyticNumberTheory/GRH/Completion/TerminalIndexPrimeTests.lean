import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexPrograms

/-! At a marked prime the local data consist of the two changed
blocks and two forward polynomial matrices. The inverse lists,
powered costs and inverse product equalities need no certificates. -/

set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

def branch (a : Data n) (p x L R A d B e : PTm n) :=
  let k := scalarAt r x
  TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
    k a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree ⋏
  identity a k L R A d B e ⋏ nonsingular a L R ⋏
  paid s τ h a k p x A d ⋏ paid s τ h a k p x B e

theorem prime_tests (a : Data 1) (G V mask L R A d B e : PTm 2) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (src : Γ ⊢[PRAAx] branch s τ h r (atInput a x) p x (inst2 L p x) (inst2 R p x)
      (inst2 A p x) (inst2 d p x) (inst2 B p x) (inst2 e p x)) :
    let w := programs s P τ h r a mask L R A d B e
    Γ ⊢[PRAAx] tests s P τ h r (a.auxiliary r) (ZB.ofNat G) (ZB.ofNat V) (atInput a x) p x
      (inst2 w.left p x) (inst2 w.right p x) (inst2 w.inverseLeft p x) (inst2 w.inverseRight p x)
      (w.lossLeft.val p x) (w.lossRight.val p x) := by
  dsimp only [programs]
  rw [inverse_at,inverse_at,cost_at]
  dsimp only [branch] at src
  ipra_rcases src as ⟨cols,f,hy,l,b⟩
  have t := of_determinants s P τ h r (a.auxiliary r) G V (atInput a x) p x
    (inst2 L p x) (inst2 R p x) (inst2 A p x) (inst2 d p x) (inst2 B p x) (inst2 e p x)
    hp hm cols f hy l b
  exact t.andE₂

theorem support (a : TerminalTraceGram.Data 1) (G V mask L R A d B e U : PTm 2) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (off : Γ ⊢[PRAAx] inst2 mask p x ≐ zero ⟶
      localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat G) (ZB.ofNat V)
        ((a.field r).A r) a.degree p x (inst2 U p x))
    (onPrime : Γ ⊢[PRAAx] neg (inst2 mask p x ≐ zero) ⟶
      branch s τ h r (atInput (a.field r) x) p x (inst2 L p x) (inst2 R p x)
        (inst2 A p x) (inst2 d p x) (inst2 B p x) (inst2 e p x)) :
    let w := programs s P τ h r (a.field r) mask L R A d B e
    Γ ⊢[PRAAx] w.support a s P τ h r (ZB.ofNat G) (ZB.ofNat V) U p x := by
  refine .andI off (.impI ?_)
  exact prime_tests s P τ h r (a.field r) G V mask L R A d B e p x hp.wk hm.wk
    (onPrime.wk.impE (.hyp (by simp [programs])))

#print axioms prime_tests
#print axioms support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
