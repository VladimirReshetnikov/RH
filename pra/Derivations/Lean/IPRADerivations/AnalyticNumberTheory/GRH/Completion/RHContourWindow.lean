import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindowCosts

/-! A computed refinement suffices to derive norm at most five for
the determinant rectangle from a polynomial approximation to the
reference model on its four sides. The approximation remains an input. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn refinement_ge)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (baseBound rawDen raw_den_positive initial_bounded)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal qone bound_congr)
open GaussianRationalUniformFirstOrderPolynomial (mass)
open RationalArgmin (denominator_positive)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (denominatorOf numeratorOf)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedInteriorCommonMesh (common_denominator_positive)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RHContourChartPoles (pole origin unit_point exterior)
open RHContourModelBound (meshFloor model)
open RHContourWindowCosts (accuracy radius radius_positive radius_fits disk_cap base_bound room
  payment perimeter)
open WeightedContourContradiction (reference_contour_upper)
open WeightedContourNode (residue)
open WeightedContourRH (chartOrigin)
open WeightedContourSides (chartAgreeH chartAgreeV)
open WeightedContourTables (weightTable polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rectangle and its two lists, the reference transform with
pole β = C/E, and the proposed polynomial window. -/
structure Window (n : ℕ) where
  J : PTm n
  S : PTm n
  X : PTm n
  U : PTm n
  H : PTm n
  Ru : PTm n
  Rt : PTm n
  K : PTm n
  C : PTm n
  E : PTm n
  κ : PTm n
  f : PTm n
  Pw : PTm n
  d : PTm n

namespace Window

variable (w : Window n)

def r0 := chartOrigin w.J
def rb := pole w.J w.C w.E
def R := radius w.J w.H
def M := mass w.Pw (two*w.R)
def Mw := mass (weightTable w.f w.r0) (two*w.R)
def M₃ := mass (polyTable w.K w.rb w.κ w.f w.r0) (two*w.R)

/-- Required approximation error is 1/D. This is independent of
the window table, mesh and both root lists. -/
def D := accuracy w.Mw w.H

def Bc := positivePart (numeratorOf (baseBound (residue w.K w.rb w.f w.r0)))
def Dc := denominatorOf (baseBound (residue w.K w.rb w.f w.r0))
def Hb := cap w.J w.S w.U w.rb
def Qb := w.S*rawDen w.rb
def Nb := minDegree w.Hb w.Qb (perimeterBound w.H) w.Bc one
def poleMesh := minMesh w.Nb (perimeterBound w.H) w.Bc one
def listMesh := meshFloor w.J w.S w.U w.H w.Ru w.Rt
def G (extra : PTm n) :=
  one+w.listMesh+w.poleMesh+num 16*(w.M*w.Mw)+num 16*w.M₃+extra
def F (extra : PTm n) := w.G extra*rawDen w.rb
def A (extra : PTm n) := jointMesh (w.F extra) w.Ru w.Rt

/-- The four sides use the same table, precision, chart and lists. -/
def agreement (extra : PTm n) : Fm PTm n :=
  let a := w.A extra
  let h := chartAgreeH w.J (a*w.S) (a*w.U) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt w.Pw
  let v := chartAgreeV w.J (a*w.S) (a*w.U) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt w.Pw
  let x := leftOn a w.X
  let width := widthOn a w.S w.X
  let height := heightOn a w.U
  h x zero width one w.D ⋏ h x (zero+height) width one w.D ⋏
    v zero (x+width) height one w.D ⋏ v zero x height one w.D

theorem mesh (extra : PTm n) : Γ ⊢[PRAAx] le w.listMesh (w.F extra) :=
  le_trans (by ipra_le! using [G]) (refinement_ge (w.G extra) _ (raw_den_positive w.rb))

/-- Derive the required upper bound at every paid refinement. The
only approximation hypothesis is pointwise agreement on the contour. -/
theorem upper (extra : PTm n)
    (hS : Γ ⊢[PRAAx] le one w.S) (pos : Γ ⊢[PRAAx] le one w.X)
    (ltX : Γ ⊢[PRAAx] lt w.X w.S) (low : Γ ⊢[PRAAx] le one w.U)
    (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (hE : Γ ⊢[PRAAx] le one w.E) (β : Γ ⊢[PRAAx] lt (w.S*w.C) (w.X*w.E))
    (hP : Γ ⊢[PRAAx] length w.Pw ≐ succ w.d)
    (hf : Γ ⊢[PRAAx] qmul w.f (reciprocal w.f) ≐ qone)
    (near : Γ ⊢[PRAAx] w.agreement extra) :
    Γ ⊢[PRAAx] bounded (model w.J w.S w.X w.U w.Ru w.Rt (w.F extra)) (num 5) one := by
  let a := w.A extra
  have hG : Γ ⊢[PRAAx] le one (w.G extra) := by ipra_pos using [G]
  have gf : Γ ⊢[PRAAx] le (w.G extra) (w.F extra) :=
    refinement_ge _ _ (raw_den_positive _)
  have ga : Γ ⊢[PRAAx] le (w.G extra) a := le_trans gf
    (le_trans (refinement_ge _ _ (common_denominator_positive w.Rt))
      (refinement_ge _ _ (common_denominator_positive w.Ru)))
  have gs := le_trans ga (refinement_ge _ _ hS)
  have hAS := le_trans hG gs
  have hX : Γ ⊢[PRAAx] le w.X (two*w.S) := by ipra_le! with [ltX]
  have hR : Γ ⊢[PRAAx] le one w.R := radius_positive _ _
  have hr := Common.one_le_mul _ _ Common.one_le_two hR
  have fits := room w.J w.H a w.S w.X w.U hX high
  have cost : Γ ⊢[PRAAx] le (num 16*(w.M*w.Mw)) (a*w.S) :=
    le_trans (by ipra_le! using [G]) gs
  have costQ : Γ ⊢[PRAAx] le (num 16*w.M₃) (a*w.S) :=
    le_trans (by ipra_le! using [G]) gs
  unfold agreement at near
  ipra_rcases near as ⟨bottom,top,right,left⟩
  have small := reference_contour_upper w.J w.S w.X w.U w.H w.Ru w.Rt (w.F extra) one w.Pw w.d
    w.R w.M _ one one w.D two w.K w.rb w.κ w.f w.r0 (w.G extra) w.Mw w.M₃ one w.Hb w.Qb w.Nb
    w.Bc w.Dc hS hX high (le_trans hG gf) (le_refl _) hP hR (disk_cap _ _ hr)
    (base_bound _ _ _ _ hAS) (radius_fits _ _ _ hAS) fits hf (disk_cap _ _ hr) (disk_cap _ _ hr)
    (payment _ _ _ _ _ _ fits cost) (payment _ _ _ _ _ _ fits costQ)
    (.orI₁ (origin _ _ _ _ pos)) (.orI₂ (unit_point _ _ _ _ ltX low)) (exterior _ _ _ _ _ _ hE β)
    (.eqRefl _) hG (le_refl _) (le_refl _) (denominator_positive _) (initial_bounded _)
    (le_refl _) (by ipra_le! using [G,poleMesh]) (le_add_right _ _) bottom top right left
    (perimeter _ _ _ _ _ high)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) small

#print axioms mesh
#print axioms upper

end Window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWindow
