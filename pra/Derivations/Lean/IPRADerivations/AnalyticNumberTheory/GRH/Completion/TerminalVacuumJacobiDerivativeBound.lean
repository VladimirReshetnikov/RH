import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeSnapshot

/-! A band-uniform norm cap for the original derivative at all paid
cutoffs, independent of how the chart point is represented. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiDerivativeRows
open TerminalVacuumJacobiDerivativeSnapshot (frequencyCap subst_frequencyCap)
open TerminalVacuumJacobiDerivativeTail (derivativeCap slope_bound cutoff_tail)
open TerminalVacuumJacobiFrequencyDecay (frequency frequency_upper)
open TerminalVacuumJacobiGaugeSnapshot (sample_bound)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSummand (halfIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def rowCap (B J : PTm n) := num 16*C*frequencyCap B J
def cap (B : PTm n) := num 8*(two*derivativeCap B)+num 8*rowCap B (num 8)

ipra_subst rowCap [pw]

private theorem term_bound (back : Bool) (p q N c e H h B J j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] bounded (derivativeSample p q N c e H h a b (mode back N b j))
      (num 8*C*frequencyCap B J) one := by
  let i := mode back N b j
  let z := frequency back N j b
  have obs := sample_bound p q N c e H a b i hN he
  have slope := slope_bound (Γ := Γ) h (halfIndex i)
  have prod := bounded_product_one_right (le_refl one) obs slope
  have hz := le_trans (frequency_upper back N B j b hN band)
    (by unfold frequencyCap; ipra_le 2*sl hj : Γ ⊢[PRAAx] le (two*(j+num 3+B)) (frequencyCap B J))
  apply bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) _ prod
  change Γ ⊢[PRAAx] le (((two*C)*(num 4*z))*one) (num 8*C*frequencyCap B J*one)
  ipra_le 8*𝔞(C)*sl hz

private theorem prefix_bound (p q N c e H h B J : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] bounded (derivativeWindow p q N c e H h J a b) (J*rowCap B J) one := by
  ipra_qsum_bound (rowCap B J) one [hj] with [hN,he,band] using [derivativeWindow,subst_derivativeData,subst_rowCap]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have atSign (back : Bool) := term_bound back (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h)
    (sh B) (sh J) j (w a) (w b) hN he band (le_of_lt hj)
  have both := bounded_sum_same (le_refl one) (atSign false) (atSign true)
  have read := derivative_body_at (Γ := Δ) (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h) j (w a) (w b)
  change Δ ⊢[PRAAx] bounded _ (rowCap (sh B) (sh J)) one
  exact bound_congr read.eqSymm (by unfold rowCap; ipra_ring) (.eqRefl _) both

/-- A uniform bound on the actual derivative, independent of damping
size, chart denominator, and the late observations. -/
theorem uniform_bound (p q N c e H h B K : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hK : Γ ⊢[PRAAx] le (num 8) K)
    (hour : Γ ⊢[PRAAx] le (num 6*K) q) :
    Γ ⊢[PRAAx] bounded (derivativeWindow p q N c e H h K a b) (cap B) one := by
  let J : PTm n := num 8
  let L := monus K J
  let A := num 8*(two*derivativeCap B)
  let D := num 7*unit (num 3*J)
  have er : Γ ⊢[PRAAx] K ≐ J+L := eq_add_of_le hK
  have late := le_congr (congrMul (.eqRefl (num 6)) er) (.eqRefl _) hour
  have tail := cutoff_tail p q N c e H h B J L a b hN he hc band (le_refl _) late
  have read := sum_index_congr derivativeBody er.eqSymm (.eqRefl (derivativeData p q N c e H h a b))
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (by ipra_le!) (unit_positive _)
  have fit : Γ ⊢[PRAAx] le (A*one) (A*D) := mul_le_mul_left _ hD
  have dist := distance_radius_mono _ _ _ _ _ _ hD (le_refl one) fit
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) tail)
  exact norm_from_distance_same (le_refl one) dist (prefix_bound p q N c e H h B J a b hN he band)

#print axioms uniform_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeBound
