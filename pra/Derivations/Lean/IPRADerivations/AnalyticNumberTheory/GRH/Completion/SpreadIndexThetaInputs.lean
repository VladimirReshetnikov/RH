import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaMeasured
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaSupports

/-! # Support matrix tests on the determinant input

Use independent support weights on the two sides after the graph
change. The volume still acts on the first right column, whose
original support weight may differ from the changed weight. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalGraphColumns (S)
open RationalWeightedLocal (weightLe)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (supportTests changed_classes)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q W L x y z : PTm n}

namespace ThetaWeights

variable (v : ThetaWeights n) (a : Data 1) (cut r P : PTm 1)

def projectedWeight (b : PTm n) := multiply v.group (multiply v.response b)

def supports (p q W L x b : PTm n) :=
  let k := scalarAt r x
  weightLe p (multiply v.filling (v.projectedWeight b)) q ⋏
  supportTests p v.response b v.group (scalarAt cut x) (scalarAt a.degree x)
    (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
    (scalarAt a.group x) (scalarAt a.support x) (S W L k) k k

theorem classes_of_supports (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] v.supports a cut r P p q W L x y) :
    Γ ⊢[PRAAx] v.classes a cut r P p q W L x (v.projectedWeight y) :=
  .andI src.andE₁ (changed_classes hp hm hk hr src.andE₂)

end ThetaWeights

namespace ThetaCosts

variable (u : ThetaCosts n) (a : Data 1) (cut r : PTm 1)

def supports (p q W L x y z : PTm n) :=
  u.right.prefixBounds a cut a.original p x one ⋏
  weightLe p u.right.selected (divide q u.volume) ⋏
  u.left.supports a cut r a.conjugate p q W L x y ⋏
  u.right.supports a cut r a.original p q W L x z

theorem measured_of_supports (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (base : Γ ⊢[PRAAx] u.common a cut r p x)
    (src : Γ ⊢[PRAAx] u.supports a cut r p q W L x y z) :
    Γ ⊢[PRAAx] u.measured a cut r p q W L x := by
  unfold supports at src
  ipra_rcases src as ⟨first,ratio,left,right⟩
  exact u.measured_of_classes a cut r hp hh hr base (.andI first (.andI ratio (.andI
    (u.left.classes_of_supports a cut r a.conjugate hp hm hk hr left)
    (u.right.classes_of_supports a cut r a.original hp hm hk hr right))))

#print axioms measured_of_supports

end ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
