import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceCharacter
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxDualSupport

/-! # Ordinary shell addresses from integral lattice conditions

The input columns a,b present the array (2a+b,b). Require
annihilation by β^k modulo P and integral matrix pairings of
both columns divided by P. These conditions and nonzero radius
characterize the arrays selected by the signed series. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (layout lattice lattice_of_admissible admissible_of_lattice)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (shell position)
open TerminalVacuumUnmovedSeries (params)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def member (F f g : ZB) (L P k x : PTm n) :=
  le one (shell F (L*phi P) x) ⋏ lattice f g L (phi P) (num 2310) P k x

theorem support_of_member (F f g : ZB) (L P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (e : Γ ⊢[PRAAx] layout F f g L (phi P) x)
    (h : Γ ⊢[PRAAx] member F f g L P k x) :
    Γ ⊢[PRAAx] supportedArray F L P k x :=
  .andI h.andE₁ (admissible_of_lattice F f g _ _ _ _ _ _ hp hd e h.andE₂)

theorem member_of_support (F f g : ZB) (L P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (e : Γ ⊢[PRAAx] layout F f g L (phi P) x)
    (h : Γ ⊢[PRAAx] supportedArray F L P k x) :
    Γ ⊢[PRAAx] member F f g L P k x :=
  .andI h.andE₁ (lattice_of_admissible F f g _ _ _ _ _ _ hp hd e h.andE₂)

def addressLaw (F f g : ZB) (L P y k x s i : PTm n) :=
  let H := L*phi P
  let p := params L P (num 9239) y k
  layout F f g L (phi P) x ⟶
    (member F f g L P k x ⟶ occurs F L P y k x (shell F H x) (position support F H p x)) ⋏
    (occurs F L P y k x s i ⟶ member F f g L P k x ⋏ atRank F L P y k x s i)

theorem address_law (F f g : ZB) (L P y k x s i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k)) :
    Γ ⊢[PRAAx] addressLaw F f g L P y k x s i := by
  refine .impI (.andI (.impI ?_) (.impI ?_))
  · exact enumerate F L P y k x hp.wk.wk
      (support_of_member F f g L P k x hp.wk.wk hd.wk.wk Prf.hyp1 Prf.hyp0)
  · ipra_branch h
    have a := identify F L P y k x s i hp.wk.wk h
    exact .andI (member_of_support F f g L P k x hp.wk.wk hd.wk.wk Prf.hyp1 a.andE₁) a.andE₂

theorem address_law_closed (F f g : ZB) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (addressLaw F f g (var 0) (conductor (var 1) (var 2)) (var 3)
        (var 1 + var 2 + num 3) (var 4) (var 5) (var 6)) :=
  closeUniv 7 (address_law F f g _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _))

#print axioms support_of_member
#print axioms member_of_support
#print axioms address_law
#print axioms address_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
