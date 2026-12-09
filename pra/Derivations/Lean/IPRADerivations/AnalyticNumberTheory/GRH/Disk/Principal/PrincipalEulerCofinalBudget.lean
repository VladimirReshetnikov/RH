import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshComparator
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedCofinalTail
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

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
  let g := binaryLength (num 128*L)
  have cap := majorant_caps q J hq
  have hA : Γ ⊢[PRAAx] le A (unit m) := cap.andE₂.andE₁
  have hq' : Γ ⊢[PRAAx] le q (unit m) := le_trans (le_succ_self q) cap.andE₂.andE₂
  have m7 : Γ ⊢[PRAAx] le (num 7) m := le_trans (le_of_eq_add (d := num 11) (by ipra_ring)) cap.andE₁
  have m1 : Γ ⊢[PRAAx] le one m := le_trans (Common.one_le_succ _) m7
  have h128 : Γ ⊢[PRAAx] le (num 128) (unit m) := le_congr (pw_numeral 2 7) (.eqRefl _) (unit_monotone m7)
  have c100 : Γ ⊢[PRAAx] le (num 100) (unit m) := le_trans (le_of_eq_add (d := num 28) (by ipra_ring)) h128
  have c10 : Γ ⊢[PRAAx] le (num 10) (unit m) := le_trans (le_of_eq_add (d := num 90) (by ipra_ring)) c100
  have c9 : Γ ⊢[PRAAx] le (num 9) (unit m) := le_trans (le_of_eq_add (d := one) (by ipra_ring)) c10
  have c3 : Γ ⊢[PRAAx] le (num 3) (unit m) := le_trans (le_of_eq_add (d := num 6) (by ipra_ring)) c9
  have c2 : Γ ⊢[PRAAx] le two (unit m) := le_trans (le_of_eq_add (d := one) (by ipra_ring)) c3
  have c1 : Γ ⊢[PRAAx] le one (unit m) := unit_positive m
  have half : Γ ⊢[PRAAx] pred (unit two) ≐ num 3 :=
    (congrPred (pw_numeral 2 2)).eqTrans (pred_succ _)
  have w : Γ ⊢[PRAAx] le (widthFactor q two) (unit (m+m)) :=
    product (le_congr half.eqSymm (.eqRefl _) c3) hq'
  have head := product hA (product (product c2 (product hq' c2)) (plus c3 (product w (plus (product c9 hA) c2))))
  have ratio := plus (plus (product c100 (product hA hA)) (product c9 hA)) c10
  have defect := plus (product c3 ratio) c1
  have raw := product c2 (plus head (product w defect))
  change Γ ⊢[PRAAx] le (two*cost q A A A two) (unit (m*(num 13+num 11*(g+num 5))))
  refine le_trans raw (unit_monotone ?_)
  ipra_le 6*sl m1+41*sl (zero_le m)+11*sl (zero_le (g*m))

theorem cutoff_length (q J L k s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] le (meshExponent q J L) s) :
    Γ ⊢[PRAAx] le (num 10*anchor J) (shortCutoff q (activeShell q J s k)) := by
  let E := meshExponent q J L
  let m := majorantBits q J
  let g := binaryLength (num 128*L)
  let t := suffixPrecision q J s k
  have caps := majorant_caps q J hq
  have ten : Γ ⊢[PRAAx] le (num 10) (unit m) := le_trans (le_of_eq_add (d := num 6) (by ipra_ring))
    (le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone (le_trans (le_of_eq_add (d := num 14) (by ipra_ring)) caps.andE₁)))
  have amt := product ten caps.andE₂.andE₁
  have fit : Γ ⊢[PRAAx] le (m+m) E := by
    change Γ ⊢[PRAAx] le (m+m) (m*(num 13+num 11*(g+num 5)))
    ipra_le 66*sl (zero_le m)+11*sl (zero_le (m*g))
  have ht : Γ ⊢[PRAAx] le (m+m) t := le_trans fit (le_trans hs (le_add_right _ _))
  have size : Γ ⊢[PRAAx] le (m+m) (two*activeShell q J s k) := by
    change Γ ⊢[PRAAx] le (m+m) (two*(num 5*t))
    ipra_le sl ht+9*sl (zero_le t)
  exact le_trans amt (le_trans (unit_monotone size) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq)))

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
  let t := suffixPrecision q J s k
  have es : Γ ⊢[PRAAx] le E s := le_trans (le_succ_self E) (le_trans (le_add_right _ _) (le_add_right _ _))
  have et : Γ ⊢[PRAAx] le E t := le_trans es (le_add_right _ _)
  have eτ : Γ ⊢[PRAAx] le (E+E) τ := by
    change Γ ⊢[PRAAx] le (E+E) (num 5*t)
    ipra_le 2*sl et+3*sl (zero_le t)
  have tail := le_trans (product (cutoff_cost q J L hq) hF) (unit_monotone eτ)
  have z : Γ ⊢[PRAAx] le ((monus A one+A+one)*num 4) C := le_trans
    (mul_le_mul_left (monus A one+A+one) (le_of_eq_add (d := num 11) (by ipra_ring))) (le_add_right (prefixCost A) _)
  have c := binary_length_correct (Γ := Γ) C
  have prod := product (product hF (le_trans z c.andE₁)) (binary_length_correct (Γ := Γ) H).andE₁
  have ee : Γ ⊢[PRAAx] le (E+binaryLength C+binaryLength H) (inputPrecision s H) := add_le_add_right _ (add_le_add_right _
    (le_trans (le_succ_self E) (le_add_right _ _)))
  exact .andI tail (le_congr (by unfold rowCost; ipra_ring) (.eqRefl _) (le_trans prod (unit_monotone ee)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalBudget
