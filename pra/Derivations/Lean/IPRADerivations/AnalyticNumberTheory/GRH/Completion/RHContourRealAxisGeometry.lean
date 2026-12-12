import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshApart

/-! The exact real step and the finite character-table caps. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (ordinals)
open FinePositionApart (fine_anchor fine_point_caps)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qsub_congr)
open GeneratedExponentTables (count)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyPropagation (familyMesh)
open QuarticTaylorCoefficientProgram (anchor)
open RHContourRealCentre (centres denominator index index_split point_at)
open RHContourRealPath (scale_positive steps)
open RealSegmentVertex (real_step vertex_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_stage (q J k kp W E H : PTm 1) (C i x : PTm n)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hW : Γ ⊢[PRAAx] le one (inst1 W x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hH : Γ ⊢[PRAAx] le one (inst1 H x))
    (hC : Γ ⊢[PRAAx] le C (inst1 E x)) (half : Γ ⊢[PRAAx] le (inst1 E x) (two*C+one))
    (hi : Γ ⊢[PRAAx] lt i (steps (inst1 W x) C (inst1 E x) (inst1 H x))) :
    let z := inst2 (centres J W E H) i x
    let b := denominator (inst1 W x) (inst1 E x) (inst1 H x)
    let h := radiusPoint one b
    Γ ⊢[PRAAx] bounded z (anchor (inst1 J x)) one ⋏
      familyMesh charTableF (centres J W E H) (ordinals (succ (count (inst1 q x))))
        (charData (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (succ (count (inst1 q x))) h (num 16) (charCap (inst1 q x) (inst1 J x)) i x := by
  intro z b h
  let J₀ := inst1 J x
  let W₀ := inst1 W x
  let E₀ := inst1 E x
  let H₀ := inst1 H x
  have loc := RHContourRealMeshApart.vertex J₀ W₀ C E₀ H₀ i hW hE hH hC half (le_of_lt hi)
  have cap := fine_point_caps (inst1 q x) J₀ (inst1 k x) (inst1 kp x) _ hq loc.andE₂
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [scale_positive _ _ _ hW hE hH] using [b,denominator]
  have before : Γ ⊢[PRAAx] lt i (index W₀ E₀ H₀) :=
    lt_of_lt_of_le hi (le_congr (.eqRefl _) (index_split W₀ C E₀ H₀ hE hC).eqSymm (le_add_right _ _))
  have move := (qsub_congr (vertex_congr (.eqRefl J₀) (.eqRefl b) (.eqRefl zero)
    (Common.monus_succ_of_lt before) (.eqRefl zero)) (.eqRefl h)).eqTrans
      (real_step J₀ b (monus (index W₀ E₀ H₀) (succ i)) hb)
  unfold familyMesh
  simp only [z,point_at]
  exact .andI (fine_anchor J₀ _ loc.andE₂) (.andI move (.andI loc.andE₁ cap))

#print axioms at_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisGeometry
