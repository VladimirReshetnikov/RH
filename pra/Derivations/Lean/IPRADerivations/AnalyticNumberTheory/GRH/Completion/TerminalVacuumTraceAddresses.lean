import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTracePrograms
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxArrays
import IPRADerivations.Combinatorics.SignedBoxDecoded

/-! # Exact enumeration in the ordinary signed series

Every nonzero array passing the original column congruences
has one address. Conversely a valid address always provides
such an array. All operations act on integer values. -/

set_option autoImplicit false
set_option maxHeartbeats 2080000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (admissible admissible_of_accepts accepts_encode)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell
  (word size shell encode position represents decoded represents_decoded at_position
    canonical_address represented_nonzero)
open TerminalVacuumUnmovedSeries (params)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supportedArray (f : ZB) (L P k x : PTm n) :=
  le one (shell f (L*phi P) x) ⋏ admissible f L (phi P) P (root (num 2310) k) x

def occurs (f : ZB) (L P y k x s i : PTm n) :=
  let H := L*phi P
  let p := params L P (num 9239) y k
  lt i (size support H s p) ⋏ represents f H x s (word support H s p i)

def atRank (f : ZB) (L P y k x s i : PTm n) :=
  let H := L*phi P
  let p := params L P (num 9239) y k
  (s ≐ shell f H x) ⋏ (i ≐ position support f H p x)

theorem enumerate (f : ZB) (L P y k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] supportedArray f L P k x) :
    let H := L*phi P
    let p := params L P (num 9239) y k
    Γ ⊢[PRAAx] occurs f L P y k x (shell f H x) (position support f H p x) :=
  at_position support f _ _ x h.andE₁
    (le_congr (.eqRefl _) (support_at L P y k _ _).eqSymm
      (accepts_encode f L _ P _ x hp h.andE₂))

theorem identify (f : ZB) (L P y k x s i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] occurs f L P y k x s i) :
    Γ ⊢[PRAAx] supportedArray f L P k x ⋏ atRank f L P y k x s i := by
  have e := selected L P y k s i h.andE₁
  exact .andI (.andI (represented_nonzero h.andE₁ h.andE₂)
    (admissible_of_accepts f L _ P _ x s _ hp h.andE₂ e)) (canonical_address h.andE₁ h.andE₂)

theorem decode (L P y k s i : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (size support (L*phi P) s (params L P (num 9239) y k))) :
    let z := pairT s (word support (L*phi P) s (params L P (num 9239) y k) i)
    Γ ⊢[PRAAx] supportedArray decoded L P k z ⋏ atRank decoded L P y k z s i :=
  identify decoded L P y k _ s i hp (.andI hi (represents_decoded _ _ _))

def enumeration (f : ZB) (L P y k x s i : PTm n) :=
  let H := L*phi P
  let p := params L P (num 9239) y k
  (supportedArray f L P k x ⟶ occurs f L P y k x (shell f H x) (position support f H p x)) ⋏
  (occurs f L P y k x s i ⟶ supportedArray f L P k x ⋏ atRank f L P y k x s i)

theorem enumeration_closed (f : ZB) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7 (enumeration f (var 0) (conductor (var 1) (var 2))
      (var 3) (var 1 + var 2 + num 3) (var 4) (var 5) (var 6)) := by
  refine closeUniv 7 (.andI (.impI ?_) (.impI ?_))
  · exact enumerate f _ _ _ _ _ (conductor_positive _ _) Prf.hyp0
  · exact identify f _ _ _ _ _ _ _ (conductor_positive _ _) Prf.hyp0

#print axioms enumerate
#print axioms identify
#print axioms decode
#print axioms enumeration_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
