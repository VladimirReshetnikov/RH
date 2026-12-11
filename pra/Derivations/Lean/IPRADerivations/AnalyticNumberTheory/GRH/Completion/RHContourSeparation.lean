import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTube
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles

/-! A common pointwise interface for clearance from marked roots and
from the twisted report. Every node belongs to the original closed
rectangle even on an arbitrarily fine refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code)
open ContourJoinNodeClear (onContour)
open GaussianRationalHorner (ofGaussian_represents represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_represents)
open GaussianRootAlgebra (equal_refl)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open RHContourTube (guarded separation)
open TubeMarksNodes (factorsApart)

open private scalar_cross from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportQuery

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (J S X U R A x : PTm n) : Fm PTm n :=
  .all (onContour (Syn.shift A) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift x) (var 0) ⟶
    factorsApart (Syn.shift R) (centered (Syn.shift J) (Syn.shift x) (Syn.shift A*Syn.shift S)
      (var 0) (Syn.shift A*Syn.shift U)) one (Syn.shift S))
ipra_subst column [Syn.shift_subst,Syn.subst_shift]

def mesh (J S X U R A : PTm n) : Fm PTm n :=
  .all (column (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
    (Syn.shift R) (Syn.shift A) (var 0))
ipra_subst mesh [Syn.shift_subst,Syn.subst_shift]

def separated (J S X U R : PTm n) : Fm PTm n :=
  .all (le one (var 0) ⟶ mesh (Syn.shift J) (Syn.shift S) (Syn.shift X)
    (Syn.shift U) (Syn.shift R) (var 0))
ipra_subst separated [Syn.shift_subst,Syn.subst_shift]

theorem of_guarded (J S X U R : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (gu : Γ ⊢[PRAAx] guarded J S X U R) :
    Γ ⊢[PRAAx] separated J S X U R := by
  unfold separated
  ipra_enter [hA] with [hS,gu]
  unfold mesh
  ipra_enter [on] with [hA,hS,gu]
  exact separation _ _ _ _ _ _ _ _ hS hA gu on

theorem at_node (J S X U R A x j : PTm n)
    (h : Γ ⊢[PRAAx] separated J S X U R) (hA : Γ ⊢[PRAAx] le one A)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) j (A*U)) one S := by
  ipra_specialize h at A as cols with [hA] using [separated]
  ipra_specialize cols at x as col using [mesh]
  ipra_elim col at j with [on] using [column]

theorem coordinates (J x E j t r : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (eq : Γ ⊢[PRAAx] r ≐ centered J x E j t) :
    Γ ⊢[PRAAx] (E*realPositive J r ≐ E*realNegative r+rawDen r*x) ⋏
      (E*imagPositive r+rawDen r*t ≐ E*imagNegative r+rawDen r*j) := by
  let Z := code (⟨x,E*anchor J⟩ : ZT n) (⟨j,t⟩ : ZT n)
  have rep := represents_congr eq.eqSymm (equal_refl Z) (.eqRefl _) (ofGaussian_represents Z E hE)
  have raw := raw_represents (Γ := Γ) r
  refine .andI ?_ ?_
  · have h := ZT.toZ_eq (scalar_cross (fstT r) E (rawDen r) (re Z) (re (rawGaussian r))
      rep.andE₁ raw.andE₁)
    apply deriveNat
    simp only [realPositive,realNegative,Z,ZT.toZ_mul,ZT.toZ_ofNat,eval_re_code] at h ⊢
    simp only [ZT.toZ] at h
    ipra_simps
    linear_combination h
  · have h := ZT.toZ_eq (scalar_cross (sndT r) E (rawDen r) (im Z) (im (rawGaussian r))
      rep.andE₂ raw.andE₂)
    apply deriveNat
    simp only [imagPositive,imagNegative,Z,ZT.toZ_mul,ZT.toZ_ofNat,eval_im_code] at h ⊢
    simp only [ZT.toZ] at h
    ipra_simps
    linear_combination h

theorem hit (J S X U A x j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] crossingBit J S X U (centered J x (A*S) j (A*U)) ≐ one := by
  let r := centered J x (A*S) j (A*U)
  let D := rawDen r
  have hAS := Common.one_le_mul _ _ hA hS
  ipra_rcases coordinates J x (A*S) j (A*U) r hAS (.eqRefl _) as ⟨reP,imP⟩
  have lo := mul_le_mul_left D on.andE₁.andE₁
  have hi := mul_le_mul_left D on.andE₁.andE₂.andE₁
  have top := mul_le_mul_left D on.andE₁.andE₂.andE₂
  apply (crossing_bit_iff J S X U r).andE₂.impE
  change Γ ⊢[PRAAx] le (X*D+S*realNegative r) (S*realPositive J r) ⋏
    le (realPositive J r) (two*D+realNegative r) ⋏
    le (S*imagNegative r) (U*D+S*imagPositive r) ⋏ le (S*imagPositive r) (U*D+S*imagNegative r)
  refine .andI (Common.mul_cancel_le hA ?_) (.andI (Common.mul_cancel_le hAS ?_)
    (.andI (Common.mul_cancel_le hA ?_) (Common.mul_cancel_le hA ?_)))
  · ipra_le! with [lo,reP] using [D]
  · ipra_le! with [hi,reP] using [D]
  · ipra_le! with [imP] using [D]
  · ipra_le! with [top,imP] using [D]

#print axioms of_guarded
#print axioms at_node
#print axioms hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSeparation
