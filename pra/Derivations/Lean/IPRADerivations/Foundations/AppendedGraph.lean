import IPRADerivations.Foundations.BoundedPairPrefix
import IPRADerivations.Foundations.GuardedTotalization

/-! # Testing a graph by appending a point

The first M rows list the value and argument of a function. If an
extra pair creates no more than M distinct rows, its argument is in
range and its first coordinate is the corresponding function value. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M i w y r : PTm n}

def graphData (M w y r : PTm n) := pairT (pairT M w) (pairT y r)

def graphLeft (V : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  sel (eqb (var 0) (fstT z)) (fstT (sndT (var 1))) (inst2 V (var 0) (sndT z))

def graphRight : PTm 2 :=
  sel (eqb (var 0) (fstT (fstT (var 1)))) (sndT (sndT (var 1))) (var 0)

def graphBound (V : PTm 2) (M w y r : PTm n) :=
  le (size (joint (graphLeft V) graphRight) (succ M) (graphData M w y r)) M

ipra_subst graphData [subst_pairT]
ipra_subst graphBound [subst_size,subst_graphData]

theorem graphLeft_at (V : PTm 2) (M w y r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (graphLeft V) i (graphData M w y r) ≐
      sel (eqb i M) y (inst2 V i w) := by
  ipra_eval! [graphLeft,graphData,sel,subst_eqb,subst_inst2]

theorem graphRight_at (M w y r i : PTm n) :
    Γ ⊢[PRAAx] inst2 graphRight i (graphData M w y r) ≐ sel (eqb i M) r i := by
  ipra_eval! [graphRight,graphData,sel,subst_eqb]

theorem graphLeft_lt (V : PTm 2) (w y r : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 (graphLeft V) i (graphData M w y r) ≐ inst2 V i w :=
  (graphLeft_at V M w y r i).eqTrans (sel_zero (eqb_of_ne (Common.ne_of_lt hi)))

theorem graphRight_lt (w y r : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 graphRight i (graphData M w y r) ≐ i :=
  (graphRight_at M w y r i).eqTrans (sel_zero (eqb_of_ne (Common.ne_of_lt hi)))

theorem graphLeft_last (V : PTm 2) (M w y r : PTm n) :
    Γ ⊢[PRAAx] inst2 (graphLeft V) M (graphData M w y r) ≐ y :=
  (graphLeft_at V M w y r M).eqTrans (sel_one (eqb_of_eq (.eqRefl M)))

theorem graphRight_last (M w y r : PTm n) :
    Γ ⊢[PRAAx] inst2 graphRight M (graphData M w y r) ≐ r :=
  (graphRight_at M w y r M).eqTrans (sel_one (eqb_of_eq (.eqRefl M)))

theorem graph_value (V : PTm 2) (cap : Γ ⊢[PRAAx] graphBound V M w y r) :
    Γ ⊢[PRAAx] lt r M ⋏ y ≐ inst2 V r w := by
  unfold graphBound at cap
  have h := appended_pair (V := V) (x := w) cap
    (by ipra_enter [hi] using [subst_graphData]; exact graphRight_lt _ _ _ hi)
    (by ipra_enter [hi] using [subst_graphData,subst_inst2]; exact graphLeft_lt V _ _ _ hi)
  have last := graphRight_last (Γ := Γ) M w y r
  exact .andI (lt_congr last (.eqRefl _) h.andE₁) ((graphLeft_last V M w y r).eqSymm.eqTrans
    (h.andE₂.eqTrans (congrInst2 V last (.eqRefl w))))

#print axioms subst_graphData
#print axioms subst_graphBound
#print axioms graphLeft_at
#print axioms graphRight_at
#print axioms graphLeft_lt
#print axioms graphRight_lt
#print axioms graphLeft_last
#print axioms graphRight_last
#print axioms graph_value

end LeanProofs.IPRA.Foundations.BoundedClasses
