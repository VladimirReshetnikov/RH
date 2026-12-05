import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalActiveFold
import IPRADerivations.Core.BinderTactics

/-! Pay the literal endpoint corrections on the same active integer
prefix as the variable switched Euler observation. -/

set_option autoImplicit false
set_option maxHeartbeats 920000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveFoldTerminal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRationalActiveFold (active_fold_against_observation observedInput observedRows originalInput originalRows original_row_at)
open PrimeRemainderRationalFold (entryBody fold_row_terminal_error normalizedSeries subst_foldData subst_largeBaseAt terminalCostBody)
open PrimeRemainderVariableFiniteEuler (observedMean)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

def entryRows (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) : PTm 2 :=
  multiplyBody (shiftBody (entryBody grid horizon U V data))

def entryInput (data : SmoothingData) (x : PTm n) : PTm n :=
  pairT (radiusPoint one (fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x))) x

ipra_subst entryInput [subst_scalarAt,fact,subst_ap2]

private theorem shift_original_input (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) :
    Syn.shift (originalInput grid horizon U V data x) = originalInput grid horizon U V data (Syn.shift x) := by
  simp only [originalInput,Syn.shift,subst_pairT,subst_foldData,subst_scalarAt,subst_largeBaseAt,subst_radiusPoint,
    PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_ap2,fact]

/-- At each supported positive integer, pay the actual terminal cost
on the same denominator used for the variable entry comparison. -/
def terminalPayments (f : PTm 2) (X x H v E D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift X) ⟶
    le (inst2 f (succ (var 0)) (Syn.shift x)*Syn.shift D) (Syn.shift E*(Syn.shift H*unit (Syn.shift v))))

ipra_subst terminalPayments [Syn.subst_shift,Syn.shift_subst]

private theorem payment_at (f : PTm 2) (X x H v E D i : PTm n)
    (payments : Γ ⊢[PRAAx] terminalPayments f X x H v E D) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] le (inst2 f (succ i) x*D) (E*(H*unit v)) := by
  ipra_elim payments at i with [hi] using [terminalPayments]

private theorem entry_row_at (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (entryRows grid horizon U V data) i (entryInput data x) ≐
      qmul (radiusPoint one (fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)))
        (inst2 (entryBody grid horizon U V data) (succ i) x) := by
  simpa only [entryRows,entryInput,inst2_shiftBody] using
    multiply_body_at (Γ := Γ) (shiftBody (entryBody grid horizon U V data)) _ i x

/-- Lift paid terminal-free row comparisons to the actual original
prime component. The terminal and comparison allowances add on each row. -/
theorem active_fold_against_paid_entries (o : Observation) (U V : PTm 1) (data : SmoothingData)
    (x q d c l K b m v E A D : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (hGap : Γ ⊢[PRAAx] le (scalarAt V x)
      (succ (scalarAt o.grid.denominator x)*monus (scalarAt V x) (scalarAt U x)))
    (hTail : Γ ⊢[PRAAx] le (scalarAt o.grid.denominator x*v) (scalarAt o.length x))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hD : Γ ⊢[PRAAx] le one D) :
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    (Γ ⊢[PRAAx] terminalPayments (terminalCostBody o.grid o.length data) X x H v E D) →
    (Γ ⊢[PRAAx] termsDistance (entryRows o.grid o.length U V data) observedRows X
      (entryInput data x) (observedInput q d c l K b m) A D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one H) (normalizedSeries o.grid o.length U V data x))
      (qmul (radiusPoint b (b+m)) (observedMean q d c l K b m X)) (X*(E+A)) D) := by
  intro X H pay rows
  let f := originalRows o.grid o.length U V data
  let g := entryRows o.grid o.length U V data
  let y := originalInput o.grid o.length U V data x
  let z := observedInput q d c l K b m
  let w := entryInput data x
  have exactRows : Γ ⊢[PRAAx] termsDistance f observedRows X y z (E+A) D := by
    ipra_enter [hi] with [hS,hV,huv,hGap,hTail,hD,pay] using
      [termsDistance,subst_scalarAt,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_ap2,fact]
    let i : PTm (n+1) := var 0
    let x' := Syn.shift x
    let S := scalarAt o.grid.denominator x'
    let H' := fact (scalarAt data.cutoff x')*fact (scalarAt data.horizon x')
    let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
    let D' := Syn.shift D
    let E' := Syn.shift E
    let v' := Syn.shift v
    let C' := inst2 (terminalCostBody o.grid o.length data) (succ i) x'
    let y' := originalInput o.grid o.length U V data x'
    let w' := entryInput data x'
    let z' := Syn.shift z
    have hH : Δ ⊢[PRAAx] le one H' := positive_product _ _ (factorial_positive _) (factorial_positive _)
    have paid : Δ ⊢[PRAAx] le (C'*D') (E'*(H'*unit v')) := by
      apply payment_at (terminalCostBody o.grid o.length data) (Syn.shift X) x' H' v' E' D' i _ hi
      simpa only [Δ,i,x',H,H',v',E',D',Syn.shift,fact,subst_scalarAt,PTm.subst_mul,PTm.subst_zero,subst_ap2] using pay
    have tail := fold_row_terminal_error o.grid o.length U V data x' S v' (succ i) hS hV huv hGap hTail
    have scaled := distance_mul_left hH (unit_positive v') (radius_bounded one H' hH) tail
    have fromSource : Δ ⊢[PRAAx] distanceBounded (inst2 f i y') (inst2 g i w') E' D' :=
      distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hH (unit_positive v')) hD
        (le_congr (congrMul (one_mul C').eqSymm (.eqRefl D')) (.eqRefl _) paid)
        (distance_congr (original_row_at o.grid o.length U V data i x').eqSymm
          (entry_row_at o.grid o.length U V data i x').eqSymm (.eqRefl _) (.eqRefl _) scaled)
    have fromEntry : Δ ⊢[PRAAx] distanceBounded (inst2 g i w') (inst2 observedRows i z') (Syn.shift A) D' := by
      apply term_distance_at _ _ (Syn.shift X) _ _ _ _ i _ hi
      simpa only [Δ,i,g,w,w',z',x',D',Syn.shift,Fm.shift,subst_termsDistance,subst_entryInput]
        using rows.shift.wk (ψ := lt i (Syn.shift X))
    change Δ ⊢[PRAAx] distanceBounded (inst2 f i (Syn.shift y)) (inst2 observedRows i z') (E'+Syn.shift A) D'
    rw [show Syn.shift y = y' from shift_original_input o.grid o.length U V data x]
    exact distance_triangle_same _ _ _ _ _ _ hD fromSource fromEntry
  exact active_fold_against_observation o U V data x q d c l K b m (E+A) D hS hN hV hX hD exactRows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveFoldTerminal
