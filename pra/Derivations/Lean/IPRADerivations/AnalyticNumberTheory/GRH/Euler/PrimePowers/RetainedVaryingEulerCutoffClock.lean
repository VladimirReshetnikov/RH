import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoff
import IPRADerivations.Core.SumLemmas

/-! A common primitive-recursive clock for all the original divisor
comparisons through a finite Euler cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCutoffClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedVaryingEulerCoefficient (clocks coefficientClock subst_coefficientClock coefficient_clock_valid)
open RetainedVaryingEulerCutoff (cutoffClocks hyperbolicProduct rowBudget hyperbolic_product_near_log_head)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (p a b tpos tneg den : PTm n) : PTm n := pack ![p,a,b,tpos,tneg,den]

ipra_subst data [subst_pack]

private def field (j : Fin 6) (x : PTm n) : PTm n := at1 (projections 6 j) x

private theorem subst_field {r : ℕ} (j : Fin 6) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def clockBody : PTm 2 :=
  let x := var 1
  coefficientClock (field 0 x) (succ (var 0)) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)

private theorem clock_body_at (p a b tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody i (data p a b tpos tneg den) ≐ coefficientClock p (succ i) a b tpos tneg den := by
  let xs : Fin 6 → PTm n := ![p,a,b,tpos,tneg,den]
  let x := data p a b tpos tneg den
  have get (j : Fin 6) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [clockBody,inst2,subst_coefficientClock,subst_field,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  have eq : Γ ⊢[PRAAx] coefficientClock (field 0 x) (succ i) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) ≐
      coefficientClock (xs 0) (succ i) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) := by
    ipra_congr (coefficientClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [get 0,.eqRefl _,get 1,get 2,get 3,get 4,get 5] using [subst_coefficientClock]
  simpa [xs] using eq

/-- One clock accepts the entire finite interval and any previously
paid observation floor. -/
def cutoffClock (X floor p a b tpos tneg den : PTm n) : PTm n :=
  floor+ap2 (sumF clockBody) X (data p a b tpos tneg den)

ipra_subst cutoffClock [subst_ap2,subst_data]

theorem clock_accepts_floor (X floor p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] le floor (cutoffClock X floor p a b tpos tneg den) := le_add_right _ _

theorem clock_accepts_row (X floor p a b tpos tneg den i : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] le (coefficientClock p (succ i) a b tpos tneg den) (cutoffClock X floor p a b tpos tneg den) := by
  have bound := sum_term_le clockBody (x := data p a b tpos tneg den) hi
  exact le_trans (le_congr (clock_body_at p a b tpos tneg den i) (.eqRefl _) bound) (le_add_left _ _)

private theorem clocks_mono (m K L p a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] clocks m K p a b tpos tneg den) (hKL : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] clocks m L p a b tpos tneg den := by
  refine .allI (.impI ?_)
  exact le_trans (Prf.impE h.allOpen.wk Prf.hyp0) (Order.shift_le hKL).wk

theorem cutoff_clock_valid (X floor p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] cutoffClocks X (cutoffClock X floor p a b tpos tneg den) p a b tpos tneg den := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_cutoffClock]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh X) := Prf.hyp0
  exact clocks_mono (succ i) _ _ (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    (coefficient_clock_valid (sh p) (succ i) (sh a) (sh b) (sh tpos) (sh tneg) (sh den))
    (clock_accepts_row (sh X) (sh floor) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) i hi)

/-- The generated shared clock pays each literal product comparison.
An arbitrary observation floor can be included in advance. -/
theorem hyperbolic_at_cutoff_clock (q o c l floor p a b u v den X : PTm n)
    (hs : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let K := cutoffClock X floor p a b u v den
    Γ ⊢[PRAAx] distanceBounded (hyperbolicProduct q o c l K p a b u v den X)
      (GaussianRationalFiniteSum.sum RawCharacterFractionalLogWeight.body X
        (RawCharacterFractionalLogWeight.data q o c K p l a b u v den one))
      (X*rowBudget X (binaryLength X) l p) (unit p*unit l) :=
  hyperbolic_product_near_log_head q o c l _ p a b u v den X (binaryLength X) hs hb hc
    (cutoff_clock_valid X floor p a b u v den) (binary_length_correct X).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCutoffClock
