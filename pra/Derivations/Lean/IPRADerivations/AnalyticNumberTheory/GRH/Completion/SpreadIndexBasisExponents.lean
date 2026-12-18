import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPacketScales

/-! # All packet weights of the selected trace tables are computed

The stored lists used for pricing already contain the two ratios and
the selected basis. At a prime only the three numerical comparisons
and the two ratio prices remain. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalLocalClearing (Readout)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (packetScales scaled_templates scaled_auxiliary ratioList ratioPrice)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n} {z : ZT n}
variable (a : Data 1) (L A B X Y r C : PTm 1) (t : Readout n)

def packets (p x : PTm n) : BasisExponents n :=
  let side (P : PTm 1) :=
    packetScales p (scalarAt L x) (scalarAt a.degree x) (scalarAt P x)
      (scalarAt a.classes x) (scalarAt a.coordinates x) (scalarAt a.columns x)
      (scalarAt a.group x) (scalarAt a.support x) (scalarAt r x)
  ⟨side a.conjugate, side a.original⟩

theorem packet_bounds (x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let u := packets a L r p x
    Γ ⊢[PRAAx] u.actions a L p x ⋏ auxiliary u.left a L r a.conjugate p x ⋏
      auxiliary u.right a L r a.original p x :=
  .andI (.andI (scaled_templates _ _ _ _ _ _ _ _ _ hp)
    (scaled_templates _ _ _ _ _ _ _ _ _ hp))
    (.andI (scaled_auxiliary _ _ _ _ _ _ _ _ _ hp)
      (scaled_auxiliary _ _ _ _ _ _ _ _ _ hp))

def computed (p x : PTm n) :=
  packets a (a.basisCut (ratioList a L A B X Y) r C) r p x

def signedTests (p x : PTm n) (z : ZT n) :=
  let c := scalarAt C x
  let u := computed a L A B X Y r C p x
  let w := u.costs a p x c z
  let F := scalarAt (normalized a.generator a.degree) x
  let m := scalarAt a.degree x
  u.budget a t p x c z ⋏
    ratioPrice p w.gamma F (scalarAt A x) (scalarAt B x) m ⋏
    ratioPrice p w.volume F (scalarAt X x) (scalarAt Y x) m

theorem tests_of_signed (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] signedTests a L A B X Y r C t p x z) :
    Γ ⊢[PRAAx] (computed a L A B X Y r C p x).tests a L A B X Y r C t p x z := by
  have h := packet_bounds a (a.basisCut (ratioList a L A B X Y) r C) r x hp
  exact .andI src.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂ src.andE₂)))

#print axioms packet_bounds
#print axioms tests_of_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
