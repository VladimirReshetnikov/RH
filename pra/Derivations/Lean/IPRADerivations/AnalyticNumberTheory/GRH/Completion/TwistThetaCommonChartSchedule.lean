import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonChartMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeReciprocalSchedule

/-! Exact index reads for the shared detector and right-origin charts. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonChartSchedule

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (positive_product)
open Primes (fact_pos dvd_fact)
open TwistThetaCommonChartMesh (multiplier rightMesh detectorRefinement denominator halfColumnCut
  right_mesh_paid right_mesh_euler_multiple common_denominator common_detector_endpoints even_column_cut
  detector_refinement_positive common_denominator_positive)
open TwistThetaDetectorGrid (panelCount)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightGridSchedule (meshDemand)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def appendedColumns (P : PTm n) : PTm n := tailScale P*tailScale P
def columns (T P : PTm n) : PTm n := coefficientCutoff T+appendedColumns P

ipra_subst appendedColumns [tailScale]
ipra_subst columns [coefficientCutoff]

theorem reciprocal_columns_paid (T P : PTm n) : Γ ⊢[PRAAx]
    le (tailScale P*tailScale P) (columns T P) := le_add_left _ _

theorem right_grid_mesh_ready (C P B E t z T K eulerMesh : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    let D := meshDemand C P B E t z
    let W := rightMesh T K D eulerMesh
    let M := two*(T*K)*succ D
    Γ ⊢[PRAAx] le one M ⋏ le one W ⋏ le D W ⋏ (W ≐ M*eulerMesh) := by
  intro D W M
  have ready := right_mesh_paid T K D eulerMesh hT hK hEuler
  have positive : Γ ⊢[PRAAx] le one M := by ipra_pos with [hT, hK] using [M]
  exact .andI positive (.andI ready.andE₂ (.andI ready.andE₁ (right_mesh_euler_multiple T K D eulerMesh)))

/-- Read the even cut directly on the native right grid. Its half length
is positive, including the first and last coefficient in the prefix. -/
theorem right_even_column_cut (C E T K D eulerMesh k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    let V := E*fineStart C (rightMesh T K D eulerMesh)
    let J := halfColumnCut C E T K D eulerMesh k
    Γ ⊢[PRAAx] le one J ⋏ (succ k*(two*J) ≐ V) ⋏ (quo V (succ k) ≐ two*J) := by
  intro V J
  have hFactor := dvd_le (dvd_fact hk) (fact_pos C)
  have hF : Γ ⊢[PRAAx] le one (quo (fact C) (succ k)) :=
    Division.le_quo_of_mul_le (.eqRefl _) (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hFactor)
  have hJ : Γ ⊢[PRAAx] le one J := by
    ipra_pos with [hT, hK, hE, hF, hEuler] using [J, halfColumnCut, multiplier]
  have read := common_denominator (Γ := Γ) C E T K D eulerMesh
  have cut := even_column_cut C E T K D eulerMesh k hk
  have product := cut.andE₁.eqTrans read.eqSymm
  exact .andI hJ (.andI product (Division.quo_eq_mul (.eqRefl _) product.eqSymm))

def originStart (C E K D eulerMesh : PTm n) : PTm n :=
  pred (K*detectorRefinement C E D eulerMesh)

ipra_subst originStart [TwistThetaCommonChartMesh.subst_detectorRefinement]

/-- Right-origin rows are indexed by positive numerators. At the exact
left detector start, the right row address is one less than its time
numerator, so no point of the common finite interval is shifted. -/
theorem common_origin_index (C E K D eulerMesh i : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    Γ ⊢[PRAAx] succ (originStart C E K D eulerMesh+i) ≐ K*detectorRefinement C E D eulerMesh+i := by
  let P := K*detectorRefinement C E D eulerMesh
  have hP : Γ ⊢[PRAAx] le one P :=
    positive_product _ _ hK (detector_refinement_positive C E D eulerMesh hE hEuler)
  have exactStart : Γ ⊢[PRAAx] P ≐ succ (pred P) := Common.pos_of_one_le hP
  exact (succ_add (pred P) i).eqSymm.eqTrans (congrAdd exactStart.eqSymm (.eqRefl _))

/-- The right-origin suffix immediately after the detector panels starts
at the exact time 16 on the shared mesh. -/
theorem common_origin_after_detector (C E T K D eulerMesh : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    let V := E*fineStart C (rightMesh T K D eulerMesh)
    let R := detectorRefinement C E D eulerMesh
    Γ ⊢[PRAAx] succ (originStart C E K D eulerMesh+R*panelCount K T) ≐ num 16*V := by
  intro V R
  have index := common_origin_index C E K D eulerMesh (R*panelCount K T) hE hK hEuler
  have endpoint := (common_detector_endpoints C E T K D eulerMesh hT).andE₂
  exact index.eqTrans (endpoint.eqTrans (congrMul (.eqRefl _) (common_denominator C E T K D eulerMesh).eqSymm))

#print axioms right_grid_mesh_ready
#print axioms right_even_column_cut
#print axioms common_origin_index
#print axioms common_origin_after_detector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonChartSchedule
