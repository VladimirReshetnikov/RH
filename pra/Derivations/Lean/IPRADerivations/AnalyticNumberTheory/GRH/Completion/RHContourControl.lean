import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourUniformApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSegmentPath

/-! Supply the analytic controls used on the three sides. For the
model, separation follows from the original off-side conditions and
the linear table has an automatic bound. For the window we leave
the local cap explicit so the continuation cost can be independent
of the degree of the approximating polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourControl

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (diskCap)
open ChartDictionaryAffine (centreCap centre_cap_at centre_cap_of_disk)
open ContourCountRoots (offSides)
open ContourJoinNodeClear (onContour subst_onContour)
open ContourJoinNonvanishing (subst_offSides)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalL1 (rawDen subst_rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalUniformFirstOrderPolynomial (mass)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RHContourModelBound (subst_commonCap)
open RHContourSegment (node_bound)
open RHContourSegmentPath (control controls mesh column)
open RHContourUniformApart (scale centre positive)
open RHContourWindowCosts (radius disk_cap)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst scale

def diskBound (J H P : PTm n) := mass P (two*radius J H+one)
ipra_subst diskBound [radius]

theorem local_bound_of_cap (J S X U H A x j P F B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hF : Γ ⊢[PRAAx] le one F) (on : Γ ⊢[PRAAx] onContour A S X U x j)
    (bound : Γ ⊢[PRAAx] diskCap P (two*radius J H+one) one B one) :
    Γ ⊢[PRAAx] centreCap P (centered J x (A*S) j (A*U)) one (two*F) B one := by
  have cap : Γ ⊢[PRAAx] centreCap P (centered J x (A*S) j (A*U)) one one B one :=
    centre_cap_of_disk P _ (two*radius J H+one) one _ one _ one (le_refl _)
      (node_bound J A S X U H x j hA hS hX hU on) (le_refl _)
      bound
  unfold centreCap
  ipra_enter [hw] with [cap,hF]
  exact centre_cap_at _ _ one one _ _ _ cap (bounded_radius_mono _ _ _ _ _
    (Common.one_le_mul _ _ Common.one_le_two hF) (le_refl _) (by ipra_le! with [hF]) hw)

theorem local_bound (J S X U H A x j P F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hF : Γ ⊢[PRAAx] le one F) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] centreCap P (centered J x (A*S) j (A*U)) one (two*F) (diskBound J H P) one :=
  local_bound_of_cap J S X U H A x j P F _ hS hA hX hU hF on (disk_cap _ _ (le_add_left _ _))

/-- Only a local polynomial bound on disks of radius 1/(2F)
around the contour points. -/
def columnCap (J S X U P F B A x : PTm n) : Fm PTm n :=
  .all (onContour (Syn.shift A) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift x) (var 0) ⟶
    centreCap (Syn.shift P) (centered (Syn.shift J) (Syn.shift x) (Syn.shift A*Syn.shift S)
      (var 0) (Syn.shift A*Syn.shift U)) one (two*Syn.shift F) (Syn.shift B) one)
ipra_subst columnCap [Syn.shift_subst,Syn.subst_shift]

def meshCap (J S X U P F B A : PTm n) : Fm PTm n :=
  .all (columnCap (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift P)
    (Syn.shift F) (Syn.shift B) (Syn.shift A) (var 0))
ipra_subst meshCap [Syn.shift_subst,Syn.subst_shift]

def caps (J S X U P F B : PTm n) : Fm PTm n :=
  .all (le one (var 0) ⟶ meshCap (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
    (Syn.shift P) (Syn.shift F) (Syn.shift B) (var 0))
ipra_subst caps [Syn.shift_subst,Syn.subst_shift]

/-- One fallback cap computed directly from P. A sharper cap on the
disks may be important when choosing the degree and starting accuracy. -/
theorem automatic (J S X U H P F : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] caps J S X U P F (diskBound J H P) := by
  unfold caps
  ipra_enter [hA] with [hS,hX,hU,hF]
  unfold meshCap
  ipra_enter [on] with [hA,hS,hX,hU,hF]
  exact local_bound _ _ _ _ _ _ _ _ _ _ hS hA hX hU hF on

theorem of_caps (J S X U H P K rb κ f r0 Ru Rt B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (offU : Γ ⊢[PRAAx] offSides J S X U Ru) (offT : Γ ⊢[PRAAx] offSides J S X U Rt)
    (miss : Γ ⊢[PRAAx] crossingBit J S X U rb ≐ zero)
    (upper : Γ ⊢[PRAAx] caps J S X U P (scale J S U Ru Rt rb) B) :
    Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt (scale J S U Ru Rt rb)
      (diskBound J H (polyTable K rb κ f r0)) B := by
  have hF := positive J S U Ru Rt rb hS
  unfold controls
  ipra_enter [hA] with [hS,hX,hU,hF,offU,offT,miss,upper]
  ipra_specialize upper at (var 0) as cols with [hA] using [caps]
  unfold mesh
  ipra_enter [on] with [hA,hS,hX,hU,hF,offU,offT,miss,cols]
  ipra_specialize cols at (var 1) as col using [meshCap]
  ipra_specialize col at (var 0) as win with [on] using [columnCap]
  exact .andI (centre _ _ _ _ _ _ _ _ _ _ hS hA offU offT miss on)
    (.andI (local_bound _ _ _ _ _ _ _ _ _ _ hS hA hX hU hF on) win)

#print axioms automatic
#print axioms of_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourControl
