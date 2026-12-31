import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBranches
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTracePoints

/-! # The cyclotomic different at the ordinary series addresses

Each occupied address decodes to a nonzero integral pair satisfying
the quadratic power and both different conditions. The equivalent
tests at the two lifted roots use the different only at the first.
Conversely each such array, presented as (2a+b,b), occurs at its
canonical address. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (layout differentLattice different_lattice_iff branchLattice branch_lattice_iff
    rawWord integralA integralB)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (shell position)
open TerminalVacuumUnmovedSeries (params)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def differentMember (F f g : ZB) (L P k x : PTm n) :=
  le one (shell F (L*phi P) x) ⋏ differentLattice f g L (num 2310) P k x

theorem different_member_iff (F f g : ZB) (L P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (member F f g L P k x) (differentMember F f g L P k x) :=
  .iffAnd (.iffRefl _) (different_lattice_iff f g L (num 2310) P k x hp)

def branchMember (F f g : ZB) (L P k x : PTm n) :=
  le one (shell F (L*phi P) x) ⋏ branchLattice f g L P (root (num 2310) k) x

theorem branch_member_iff (F f g : ZB) (L P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k)) :
    Γ ⊢[PRAAx] Fm.iff (member F f g L P k x) (branchMember F f g L P k x) :=
  (different_member_iff F f g L P k x hp).iffTrans
    (.iffAnd (.iffRefl _) (branch_lattice_iff f g L (num 2310) P k x hp hd))

def addressFor (F f g : ZB) (L P y k x s i : PTm n) (M : Fm PTm n) :=
  let H := L*phi P
  let p := params L P (num 9239) y k
  layout F f g L (phi P) x ⟶
    (M ⟶ occurs F L P y k x (shell F H x) (position support F H p x)) ⋏
    (occurs F L P y k x s i ⟶ M ⋏ atRank F L P y k x s i)

theorem address_of_iff (F f g : ZB) (L P y k x s i : PTm n) {M : Fm PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (e : Γ ⊢[PRAAx] Fm.iff (member F f g L P k x) M) :
    Γ ⊢[PRAAx] addressFor F f g L P y k x s i M := by
  have a := address_law F f g L P y k x s i hp hd
  refine .impI (.andI (.impI ?_) (.impI ?_))
  · exact (a.wk2.impE Prf.hyp1).andE₁.impE (e.wk2.iffMpr Prf.hyp0)
  · ipra_branch h
    have p := (a.wk2.impE Prf.hyp1).andE₂.impE h
    exact .andI (e.wk2.iffMp p.andE₁) p.andE₂

theorem point_of_iff (L P y k s i : PTm n) {M : Fm PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (e : Γ ⊢[PRAAx] Fm.iff (member rawWord integralA integralB L P k (point L P y k s i)) M) :
    Γ ⊢[PRAAx] occupied L P y k s i ⟶ M :=
  .impI (e.wk.iffMp (((point_law L P y k s i hp hd).wk.impE Prf.hyp0).andE₁))

theorem different_address_closed (F f g : ZB) :
    let P : PTm 7 := conductor (var 1) (var 2)
    let k : PTm 7 := var 1 + var 2 + num 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (addressFor F f g (var 0) P (var 3) k (var 4) (var 5) (var 6)
        (differentMember F f g (var 0) P k (var 4))) :=
  closeUniv 7 (address_of_iff F f g _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)
    (different_member_iff _ _ _ _ _ _ _ (conductor_positive _ _)))

theorem different_point_closed :
    let L : PTm 6 := var 0
    let P : PTm 6 := conductor (var 1) (var 2)
    let y : PTm 6 := var 3
    let k : PTm 6 := var 1 + var 2 + num 3
    let s : PTm 6 := var 4
    let i : PTm 6 := var 5
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
      (occupied L P y k s i ⟶
        differentMember rawWord integralA integralB L P k (point L P y k s i)) :=
  closeUniv 6 (point_of_iff _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)
    (different_member_iff _ _ _ _ _ _ _ (conductor_positive _ _)))

theorem branch_address_closed (F f g : ZB) :
    let P : PTm 7 := conductor (var 1) (var 2)
    let k : PTm 7 := var 1 + var 2 + num 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (addressFor F f g (var 0) P (var 3) k (var 4) (var 5) (var 6)
        (branchMember F f g (var 0) P k (var 4))) :=
  closeUniv 7 (address_of_iff F f g _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)
    (branch_member_iff _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)))

theorem branch_point_closed :
    let L : PTm 6 := var 0
    let P : PTm 6 := conductor (var 1) (var 2)
    let y : PTm 6 := var 3
    let k : PTm 6 := var 1 + var 2 + num 3
    let s : PTm 6 := var 4
    let i : PTm 6 := var 5
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
      (occupied L P y k s i ⟶
        branchMember rawWord integralA integralB L P k (point L P y k s i)) :=
  closeUniv 6 (point_of_iff _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)
    (branch_member_iff _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)))

#print axioms different_member_iff
#print axioms branch_member_iff
#print axioms address_of_iff
#print axioms point_of_iff
#print axioms different_address_closed
#print axioms different_point_closed
#print axioms branch_address_closed
#print axioms branch_point_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
