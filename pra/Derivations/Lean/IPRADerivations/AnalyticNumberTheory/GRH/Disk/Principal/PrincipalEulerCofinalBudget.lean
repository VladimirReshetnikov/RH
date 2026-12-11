import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshComparator
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedCofinalTail
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! At an original report cutoff, the mesh exponent already pays the
cofinal variation constant. The sampled prefix's binary clock separately
covers its length and the retiming multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRegularizedCofinalTail (cost widthFactor)
open PrincipalTaylorSharedObservation (rowCost)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps activeShell suffixPrecision)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorOuterAgreement (comparisonCost prefixCost)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (precision)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product {a b s t : PTm n} (ha : Γ ⊢[PRAAx] le a (unit s)) (hb : Γ ⊢[PRAAx] le b (unit t)) :
    Γ ⊢[PRAAx] le (a*b) (unit (s+t)) :=
  GaussianRootScheduleOrder.unit_mul_bound ha hb

private theorem plus {a b s t : PTm n} (ha : Γ ⊢[PRAAx] le a (unit s)) (hb : Γ ⊢[PRAAx] le b (unit t)) :
    Γ ⊢[PRAAx] le (a+b) (unit (succ (s+t))) := by
  have h := add_le_add₂ (le_trans ha (unit_monotone (le_add_right s t))) (le_trans hb (unit_monotone (le_add_left t s)))
  exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] unit (s+t)+unit (s+t) ≐ unit (s+t)*two).eqTrans
    (pw_succ two (s+t)).eqSymm) h

theorem cutoff_cost (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let A := anchor J
    Γ ⊢[PRAAx] le (two*cost q A A A two) (unit (meshExponent q J L)) := by
  let A := anchor J
  let m := majorantBits q J
  ipra_rcases majorant_caps q J hq as ⟨m18, hA, hqS⟩
  have hq' : Γ ⊢[PRAAx] le q (unit m) := by ipra_le! with [hqS]
  have h128 : Γ ⊢[PRAAx] le (num 128) (unit m) :=
    le_congr (pw_numeral 2 7) (.eqRefl _) (unit_monotone (by ipra_le! with [m18]))
  have c2 : Γ ⊢[PRAAx] le two (unit m) := by ipra_le! with [h128]
  have c3 : Γ ⊢[PRAAx] le (num 3) (unit m) := by ipra_le! with [h128]
  have c9 : Γ ⊢[PRAAx] le (num 9) (unit m) := by ipra_le! with [h128]
  have w : Γ ⊢[PRAAx] le (widthFactor q two) (unit (m+m)) :=
    product (le_congr ((congrPred (pw_numeral 2 2)).eqTrans (pred_succ _)).eqSymm (.eqRefl _) c3) hq'
  have head := product hA (product (product c2 (product hq' c2)) (plus c3 (product w (plus (product c9 hA) c2))))
  have ratio := plus (plus (product (by ipra_le! with [h128] : Γ ⊢[PRAAx] le (num 100) (unit m)) (product hA hA))
    (product c9 hA)) (by ipra_le! with [h128] : Γ ⊢[PRAAx] le (num 10) (unit m))
  have raw := product c2 (plus head (product w (plus (product c3 ratio) (unit_positive m))))
  exact le_trans raw (unit_monotone (by ipra_le! with [m18] using [meshExponent, m]))

theorem cutoff_length (q J L k s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] le (meshExponent q J L) s) :
    Γ ⊢[PRAAx] le (num 10*anchor J) (shortCutoff q (activeShell q J s k)) := by
  let m := majorantBits q J
  ipra_rcases majorant_caps q J hq as ⟨m18, hA, _⟩
  have ten : Γ ⊢[PRAAx] le (num 10) (unit m) := le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 10) (num 16))
    (le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone (by ipra_le! with [m18])))
  have size : Γ ⊢[PRAAx] le (m+m) (two*activeShell q J s k) := by
    ipra_le! with [hs] using [meshExponent, activeShell, suffixPrecision, m]
  exact le_trans (product ten hA) (le_trans (unit_monotone size) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq)))

theorem payments (q J L k F : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le F (unit (meshExponent q J L))) :
    let A := anchor J
    let s := workingPrecision q J (precision q J L)
    let τ := activeShell q J s k
    let H := shortCutoff q τ
    Γ ⊢[PRAAx] le ((two*cost q A A A two)*F) (unit τ) ⋏
      le (rowCost H A A (num 4)*F) (unit (inputPrecision s H)) := by
  intro A s τ H
  let E := meshExponent q J L
  let C := comparisonCost q A
  have eτ : Γ ⊢[PRAAx] le (E+E) τ := by
    ipra_le! using [τ, activeShell, suffixPrecision, s, workingPrecision, precision, E]
  have z : Γ ⊢[PRAAx] le ((monus A one+A+one)*num 4) C := by
    ipra_le! using [C, comparisonCost, prefixCost]
  have prod := product (product hF (le_trans z (binary_length_correct (Γ := Γ) C).andE₁))
    (binary_length_correct (Γ := Γ) H).andE₁
  have ee : Γ ⊢[PRAAx] le (E+binaryLength C+binaryLength H) (inputPrecision s H) := by
    ipra_le! using [inputPrecision, s, workingPrecision, precision, E]
  have hrow : Γ ⊢[PRAAx] rowCost H A A (num 4)*F ≐ F*((monus A one+A+one)*num 4)*H := by
    unfold rowCost
    ipra_ring
  exact .andI (le_trans (product (cutoff_cost q J L hq) hF) (unit_monotone eτ))
    (le_congr hrow.eqSymm (.eqRefl _) (le_trans prod (unit_monotone ee)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalBudget
