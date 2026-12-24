import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiProductParameter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedLabelRepresentative
import IPRADerivations.Foundations.AppendedGraph
import IPRADerivations.Foundations.PeriodicSumLabel

/-! # Reading signed coefficients from bounds on a finite graph

Append a single pair to the graph of V on a period. A bound on
the number of distinct pairs determines the label of that place.
The signed coefficient supplies the second coordinate directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedClasses (graphBound subst_graphBound graph_value)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd subst_preservesAdd map_rem)
open ModularArithmetic (representative subst_representative dvd_representative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientProgram (x : ZB) : PTm 2 :=
  let r := fstT (var 1 : PTm 2)
  representative (fstT r) (x.val (var 0) (sndT r))

theorem coefficientProgram_at (x : ZB) (m v a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficientProgram x) i (pairT (pairT m v) a) ≐
      representative m (x.val i v) := by
  ipra_eval! [coefficientProgram,subst_representative,ZB.subst_val]

variable (V : PTm 2) (op : PTm 3) (G : PTm 2) (x : ZB)
variable {m M v w a i : PTm n}

def graphTests (M m v a w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    graphBound V (Syn.shift m) (Syn.shift w) (inst2 G (var 0) (Syn.shift a))
      (rem (representative (Syn.shift m) (x.val (var 0) (Syn.shift v))) (Syn.shift m)))

ipra_subst graphTests [↓Gcd.subst_gcd,subst_graphBound,subst_inst2,rem,subst_ap2,
  subst_representative,ZB.subst_val]

theorem graph_label (hm : Γ ⊢[PRAAx] le one m)
    (law : Γ ⊢[PRAAx] preservesAdd V op w) (period : Γ ⊢[PRAAx] inst2 V m w ≐ inst2 V zero w)
    (cap : Γ ⊢[PRAAx] graphBound V m w (inst2 G i a) (rem (representative m (x.val i v)) m)) :
    let z := pairT (pairT m v) a
    let c := inst2 (coefficientProgram x) i z
    Γ ⊢[PRAAx] dvd m (zabs (x.val i v - ZT.ofNat c)) ⋏
      inst2 V c w ≐ inst2 (withPayload G) i z := by
  intro z c
  unfold c z
  ipra_rw [coefficientProgram_at,withPayload_at] using
    [dvd,rem,subst_ap2,subst_zabs,ZT.subst_sub,ZT.subst_ofNat,subst_inst2]
  exact .andI (dvd_representative _ hm)
    ((map_rem V op w _ law period).eqTrans (graph_value V cap).andE₂.eqSymm)

theorem labels_of_graphs (hm : Γ ⊢[PRAAx] le one m)
    (law : Γ ⊢[PRAAx] preservesAdd V op w) (period : Γ ⊢[PRAAx] inst2 V m w ≐ inst2 V zero w)
    (tests : Γ ⊢[PRAAx] graphTests V G x M m v a w) :
    Γ ⊢[PRAAx] primeLabels V (coefficientProgram x) (withPayload G) x M m v (pairT (pairT m v) a) w := by
  unfold primeLabels
  ipra_enter [hi,unit] with [hm,law,period] using
    [subst_preservesAdd,subst_inst2,subst_pairT,↓Gcd.subst_gcd,dvd,rem,subst_ap2,
      subst_zabs,ZT.subst_sub,ZT.subst_ofNat,ZB.subst_val]
  exact graph_label V op G x hm law period ((tests.allOpen.wk2.impE hi).impE unit)

#print axioms coefficientProgram_at
#print axioms subst_graphTests
#print axioms graph_label
#print axioms labels_of_graphs

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
