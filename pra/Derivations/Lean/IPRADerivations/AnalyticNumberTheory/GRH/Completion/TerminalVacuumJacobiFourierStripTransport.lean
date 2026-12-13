import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFourierRowTransport
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SpecializeTactic

/-! Finite transport of a period integral across a strip from
directional derivative errors. Both the node count and the resulting
error are explicit in the native rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierStripTransport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiFourierRowTransport (cell localRows periodic_drift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Independent horizontal and transverse estimates against the
same derivative imply the finite cell estimate. -/
theorem cell_from_derivative (f : PTm 2) (x y Q h vstep E F D M i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] bounded vstep M one)
    (horizontal : Γ ⊢[PRAAx] distanceBounded (qsub (inst2 f (succ i) x) (inst2 f i x)) (qmul h Q) E D)
    (vertical : Γ ⊢[PRAAx] distanceBounded (qsub (inst2 f i y) (inst2 f i x)) (qmul (qmul vstep h) Q) F D) :
    Γ ⊢[PRAAx] cell f x y vstep (F+M*E) D i := by
  let v := qsub (inst2 f i y) (inst2 f i x)
  have step := distance_congr (.eqRefl v) (qmul_associative vstep h Q) (.eqRefl _) (.eqRefl _) vertical
  have next := distance_mul_left_one hD hM horizontal
  exact distance_triangle_same _ _ _ _ _ _ hD step (distance_symmetric _ _ _ _ hD next)

def row (f path : PTm 2) (L x vstep E D i : PTm n) : Fm PTm n :=
  let here := inst2 path i x
  localRows f L here (inst2 path (succ i) x) vstep E D ⋏ inst2 f L here ≐ inst2 f zero here

def rows (f path : PTm 2) (L J x vstep E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶
    row f path (Syn.shift L) (Syn.shift x) (Syn.shift vstep) (Syn.shift E) (Syn.shift D) (var 0))

def integral (f path : PTm 2) (L i x : PTm n) := sum f L (inst2 path i x)

def drift (f path : PTm 2) (L i x E D : PTm n) : Fm PTm n :=
  distanceBounded (integral f path L i x) (integral f path L zero x) (i*(L*E)) D

ipra_subst row
ipra_subst rows [Syn.subst_shift,Syn.shift_subst]
ipra_subst integral
ipra_subst drift

private theorem row_at (f path : PTm 2) (L J x vstep E D i : PTm n)
    (h : Γ ⊢[PRAAx] rows f path L J x vstep E D) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] row f path L x vstep E D i := by
  unfold rows at h
  ipra_specialize h at i as step with [hi] using [subst_row]
  exact step

private theorem append (f path : PTm 2) (L i x vstep E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (here : Γ ⊢[PRAAx] row f path L x vstep E D i)
    (previous : Γ ⊢[PRAAx] drift f path L i x E D) :
    Γ ⊢[PRAAx] drift f path L (succ i) x E D := by
  have h := periodic_drift f L (inst2 path i x) (inst2 path (succ i) x) vstep E D hD here.andE₁ here.andE₂
  have fit : Γ ⊢[PRAAx] L*E+i*(L*E) ≐ succ i*(L*E) := by ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) fit (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD h previous)

/-- The two finite boundary row integrals differ by at most the
number of cells times the local error. The intermediate row data are
literal outputs of the given primitive-recursive path. -/
theorem across (f path : PTm 2) (L J x vstep E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hrows : Γ ⊢[PRAAx] rows f path L J x vstep E D) :
    Γ ⊢[PRAAx] drift f path L J x E D := by
  ipra_induct_upto J (by simp [drift,distanceBounded,bounded,RationalArgmin.rationalLE,le_QF])
    using [subst_drift,subst_rows]
  · exact distance_congr (.eqRefl _) (.eqRefl _) (zero_mul _).eqSymm (.eqRefl _)
      (distance_refl_zero _ _ hD)
  · let sh := fun (t : PTm n) => Syn.shift t
    let i : PTm (n+1) := var 0
    let before := drift f path (sh L) i (sh x) (sh E) (sh D)
    let Δ := lt i (sh J) :: before :: Γ.map Fm.shift
    have positive : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk.wk
    have r : Δ ⊢[PRAAx] rows f path (sh L) (sh J) (sh x) (sh vstep) (sh E) (sh D) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_rows] using hrows.shift.wk.wk (ψ := lt i (sh J))
    exact append f path (sh L) i (sh x) (sh vstep) (sh E) (sh D) positive
      (row_at f path (sh L) (sh J) (sh x) (sh vstep) (sh E) (sh D) i r Prf.hyp0) Prf.hyp1

#print axioms cell_from_derivative
#print axioms across

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierStripTransport
