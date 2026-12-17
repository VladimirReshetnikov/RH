import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaCosts

/-! # Local graph bounds on the projected class coordinates

Apply the graph basis to each class before filling. A single weight
for these coordinates is shared by all classes on the same side.
The scalar split and the exceptional first column are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalGraphColumns (S changeTable)
open RationalIntegralColumns (weightedTail weaken_tail)
open RationalWeightedLocal (weightLe)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (fixed fixedBlock algebraic subst_algebraic)
open TerminalThetaRows (changedClasses changed_rows subst_width subst_polynomials)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q W L x y z : PTm n}

namespace ThetaWeights

variable (v : ThetaWeights n) (a : Data 1) (cut r P : PTm 1)

def classes (p q W L x y : PTm n) :=
  let m := scalarAt a.degree x
  let c := scalarAt a.classes x
  let N := scalarAt a.coordinates x
  let k := scalarAt a.columns x
  let G := scalarAt a.group x
  let X := scalarAt a.support x
  let l := scalarAt r x
  let A := algebraic (scalarAt cut x) m (scalarAt P x) c N k G X l
  weightLe p (multiply v.filling y) q ⋏
    changedClasses p y A (pred m) c N k G X (S W L l) l l

theorem changed_fixed (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (extra : Γ ⊢[PRAAx] v.extraBounds a cut r P p x)
    (src : Γ ⊢[PRAAx] v.classes a cut r P p q W L x y) :
    let b := atInput (fixed a cut r) x
    let k := scalarAt r x
    Γ ⊢[PRAAx] weightedTail p q (changeTable (scalarAt (fixedBlock a cut r P) x)
      (S W L k) b.rowCount k k b.entryDegree) b.rowCount zero k b.entryDegree := by
  have result := weaken_tail hp src.andE₁ (changed_rows hp hh extra.andE₁ hr src.andE₂)
  simpa only [atInput,fixed,fixedBlock,scalarAt,subst_polynomials,subst_algebraic,subst_width,
    PTm.subst_mul,PTm.subst_pred] using result

#print axioms changed_fixed

end ThetaWeights

namespace ThetaCosts

variable (u : ThetaCosts n) (a : Data 1) (cut r : PTm 1)

def projected (p q W L x y z : PTm n) :=
  u.right.prefixBounds a cut a.original p x one ⋏
  weightLe p u.right.selected (divide q u.volume) ⋏
  u.left.classes a cut r a.conjugate p q W L x y ⋏
  u.right.classes a cut r a.original p q W L x z

theorem measured_of_classes (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (base : Γ ⊢[PRAAx] u.common a cut r p x)
    (src : Γ ⊢[PRAAx] u.projected a cut r p q W L x y z) :
    Γ ⊢[PRAAx] u.measured a cut r p q W L x := by
  unfold projected at src
  ipra_rcases src as ⟨first,ratio,left,right⟩
  exact .andI first (.andI ratio (.andI
    (u.left.changed_fixed a cut r a.conjugate hp hh hr base.andE₁ left)
    (u.right.changed_fixed a cut r a.original hp hh hr base.andE₂.andE₁ right)))

#print axioms measured_of_classes

end ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
