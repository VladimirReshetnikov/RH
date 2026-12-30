import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLattice
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxWordLayout

/-! # Integral points and character at the actual selected words

Each occupied address gives its own integral columns. Thus the
support and character statements on selected words require only
the rank bounds. The parameters y and B are arbitrary, including
the scale and limit used by the ordinary reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (wordData rawWord integralA integralB word_represents layout word_layout character)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (word size)
open TerminalVacuumUnmovedSeries (params)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def occupied (L P y k s i : PTm n) :=
  lt i (size support (L*phi P) s (params L P (num 9239) y k))

def point (L P y k s i : PTm n) :=
  let w := word support (L*phi P) s (params L P (num 9239) y k) i
  wordData L (phi P) P (root (num 2310) k) s w

theorem read_point (L P y k s i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] occupied L P y k s i) :
    let x := point L P y k s i
    Γ ⊢[PRAAx] occurs rawWord L P y k x s i ⋏ layout rawWord integralA integralB L (phi P) x :=
  .andI (.andI hi (word_represents L _ P (root (num 2310) k) s _))
    (word_layout L _ P _ s _ hp (selected L P y k s i hi))

def pointLaw (L P y k s i : PTm n) :=
  let x := point L P y k s i
  occupied L P y k s i ⟶
    member rawWord integralA integralB L P k x ⋏ atRank rawWord L P y k x s i ⋏
      layout rawWord integralA integralB L (phi P) x

theorem point_law (L P y k s i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k)) :
    Γ ⊢[PRAAx] pointLaw L P y k s i := by
  refine .impI ?_
  ipra_branch hi
  have e := read_point L P y k s i hp.wk hi
  have a := identify rawWord L P y k _ s i hp.wk e.andE₁
  exact .andI (member_of_support rawWord integralA integralB L P k _ hp.wk hd.wk e.andE₂ a.andE₁)
    (.andI a.andE₂ e.andE₂)

theorem point_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
      (pointLaw (var 0) (conductor (var 1) (var 2)) (var 3)
        (var 1 + var 2 + num 3) (var 4) (var 5)) :=
  closeUniv 6 (point_law _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _))

theorem table_on_points (L P y k B s i t j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (hi : Γ ⊢[PRAAx] occupied L P y k s i) (hj : Γ ⊢[PRAAx] occupied L P y k t j) :
    Γ ⊢[PRAAx] tableBit L P y k B s i t j ≐
      character integralA integralB L (phi P) P (num 2310) (point L P y k s i) (point L P y k t j) := by
  have a := read_point L P y k s i hp hi
  have b := read_point L P y k t j hp hj
  exact table_on_arrays rawWord integralA integralB L P y k B s i t j _ _ hp hd
    a.andE₁ b.andE₁ a.andE₂ b.andE₂

theorem table_on_points_closed :
    let P : PTm 9 := conductor (var 1) (var 2)
    let k : PTm 9 := var 1 + var 2 + num 3
    let L : PTm 9 := var 0
    let y : PTm 9 := var 3
    let x := point L P y k (var 5) (var 6)
    let z := point L P y k (var 7) (var 8)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
      (occupied L P y k (var 5) (var 6) ⋏ occupied L P y k (var 7) (var 8) ⟶
        (tableBit L P y k (var 4) (var 5) (var 6) (var 7) (var 8) ≐
          character integralA integralB L (phi P) P (num 2310) x z)) :=
  closeUniv 9 (.impI (table_on_points _ _ _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms read_point
#print axioms point_law
#print axioms point_closed
#print axioms table_on_points
#print axioms table_on_points_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
