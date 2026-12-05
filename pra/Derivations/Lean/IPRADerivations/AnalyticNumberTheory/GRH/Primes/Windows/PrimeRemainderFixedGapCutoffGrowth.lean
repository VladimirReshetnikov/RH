import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderUniformFixedGapMesh

/-! The finite cutoff used at a fixed gap has an explicit power bound in
the dyadic size of the requested observation precision. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFixedGapCutoffGrowth

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDyadicHyperbolaTail (highScaleAt lowScaleAt splitAt thresholdAt)
open GaussianDyadicPrefixBounds (cap subst_cap)
open GaussianDyadicRowTail (cutoff subst_cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal subst_binaryLength)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrincipalRightVaryingMomentName (momentCutoff)
open RawCharacterFractionalLogName (tailIndex)
open RawCharacterFractionalLogTail (stage strideBudget)
open RawCharacterFractionalLogWeight (stride)
open RetainedVaryingEulerLogPrecision (minimumCutoff rectangularClock rectangularRadius)
open RetainedVaryingEulerLogProduct (commonThreshold)
open RetainedVaryingEulerLogRecurrence (named_cutoff_order_zero)
open RetainedVaryingEulerLogTail (rate mass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem length_le_of_budget (A k : PTm n) (h : Γ ⊢[PRAAx] le A (unit k)) :
    Γ ⊢[PRAAx] le (binaryLength A) k := by
  refine .orE (lt_or_le k (binaryLength A)) ?_ .hyp0
  exact .botE _ ((binary_length_minimal A k .hyp0).impE h.wk)

private theorem cutoff_shift (R t s : PTm n) :
    Γ ⊢[PRAAx] cutoff R (t+s) ≐ cutoff R t*unit (s*R) := by
  have add : Γ ⊢[PRAAx] (t+s)*R ≐ t*R+s*R := by ipra_ring
  exact (congrAp2 powF add (.eqRefl two)).eqTrans (pw_add two (t*R) (s*R))

private theorem cutoff_mono (R t s : PTm n) (h : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] le (cutoff R t) (cutoff R s) :=
  unit_monotone (mul_le_mul_right R h)

private theorem split_scale (R A B E s : PTm n) :
    Γ ⊢[PRAAx] le (splitAt R A B (E*unit s)) (splitAt R A B E*unit (s*R)) := by
  let C := two*(A*(two*cap B R)*unit R)
  let H := highScaleAt R A B E
  have assoc : Γ ⊢[PRAAx] (E*C)*unit s ≐ (E*unit s)*C := by ipra_ring
  have hPay : Γ ⊢[PRAAx] le ((E*unit s)*C) (unit (H+s)) :=
    le_congr assoc (congrAp2 powF (add_comm s H) (.eqRefl two)) (binary_power_budget (E*C) s)
  exact le_congr (.eqRefl _) (cutoff_shift R H s)
    (cutoff_mono R _ _ (length_le_of_budget ((E*unit s)*C) (H+s) hPay))

private theorem threshold_scale (R A B E s : PTm n) :
    Γ ⊢[PRAAx] le (thresholdAt R A B (E*unit s))
      (thresholdAt R A B E*unit (s*(R+(one+R)*R))) := by
  let H := splitAt R A B E
  let H' := splitAt R A B (E*unit s)
  let L := lowScaleAt R A B E
  let L' := lowScaleAt R A B (E*unit s)
  let C := A*(num 4*(B*unit R))
  let u := unit s
  let v := unit (s*R)
  have hi := split_scale (Γ := Γ) R A B E s
  have center : Γ ⊢[PRAAx] (E*u)*(H*v*C) ≐ (E*(H*C))*(u*v) := by ipra_ring
  have packed : Γ ⊢[PRAAx] unit (L+(s+s*R)) ≐ unit L*(u*v) :=
    (pw_add two L (s+s*R)).eqTrans (congrMul (.eqRefl _) (pw_add two s (s*R)))
  have hPay : Γ ⊢[PRAAx] le ((E*u)*(H'*C)) (unit (L+(s+s*R))) :=
    le_trans (mul_le_mul_left (E*u) (mul_le_mul_right C hi))
      (le_congr center.eqSymm packed.eqSymm
        (mul_le_mul_right (u*v) (binary_length_correct (E*(H*C))).andE₁))
  have low : Γ ⊢[PRAAx] le (cutoff R L') (cutoff R L*unit ((s+s*R)*R)) :=
    le_congr (.eqRefl _) (cutoff_shift R L (s+s*R))
      (cutoff_mono R L' _ (length_le_of_budget ((E*u)*(H'*C)) _ hPay))
  have exponents : Γ ⊢[PRAAx] s*R+(s+s*R)*R ≐ s*(R+(one+R)*R) := by ipra_ring
  have read : Γ ⊢[PRAAx] v*unit ((s+s*R)*R) ≐ unit (s*(R+(one+R)*R)) :=
    (pw_add two (s*R) ((s+s*R)*R)).eqSymm.eqTrans (congrAp2 powF exponents (.eqRefl two))
  have rearrange : Γ ⊢[PRAAx] (H*v)*(cutoff R L*unit ((s+s*R)*R)) ≐
      (H*cutoff R L)*(v*unit ((s+s*R)*R)) := by ipra_ring
  exact le_congr (.eqRefl _) (rearrange.eqTrans (congrMul (.eqRefl _) read)) (le_mul_mono hi low)

/-- Degree of the Euler threshold as a function of the dyadic precision. -/
def degree (g : PTm n) : PTm n :=
  let R := rate g zero
  R+(one+R)*R

private theorem rate_le_degree (g : PTm n) : Γ ⊢[PRAAx] le (rate g zero) (degree g) :=
  le_add_right _ _

private theorem minimum_growth (s g : PTm n) :
    Γ ⊢[PRAAx] le (minimumCutoff g zero (unit s)) (minimumCutoff g zero (unit zero)*unit (s*degree g)) := by
  let R := rate g zero
  let A := mass g zero
  let E : PTm n := rectangularClock zero (unit zero)
  have base : Γ ⊢[PRAAx] E ≐ two*rectangularRadius zero :=
    congrMul ((congrMul (.eqRefl two) (pw_zero two)).eqTrans (Common.mul_one_right two)) (.eqRefl _)
  have split : Γ ⊢[PRAAx] rectangularClock zero (unit s) ≐ E*unit s :=
    (show Γ ⊢[PRAAx] rectangularClock zero (unit s) ≐ (two*rectangularRadius zero)*unit s from by
      unfold rectangularClock
      ipra_ring).eqTrans (congrMul base.eqSymm (.eqRefl _))
  have read : Γ ⊢[PRAAx] minimumCutoff g zero (unit s) ≐ thresholdAt R A A (E*unit s) := by
    change Γ ⊢[PRAAx] thresholdAt R A A (rectangularClock zero (unit s)) ≐ thresholdAt R A A (E*unit s)
    ipra_congr (thresholdAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl R,.eqRefl A,.eqRefl A,split]
      using [thresholdAt,splitAt,highScaleAt,lowScaleAt,subst_cutoff,subst_binaryLength,subst_cap,subst_unit,
        PTm.subst_num,two]
  exact le_congr read.eqSymm (.eqRefl _) (threshold_scale R A A E s)

private theorem stage_growth (s g k : PTm n) (h : Γ ⊢[PRAAx] le (stride k g) (degree g)) :
    Γ ⊢[PRAAx] le (stage (tailIndex s k g) k g) (stage (tailIndex zero k g) k g*unit (s*degree g)) := by
  let R := stride k g
  have ht : Γ ⊢[PRAAx] tailIndex s k g ≐ tailIndex zero k g+s := by
    unfold tailIndex
    ipra_ring
  have eq := (congrAp2 powF (congrMul ht (.eqRefl R)) (.eqRefl two)).eqTrans
    (cutoff_shift R (tailIndex zero k g) s)
  exact le_congr eq.eqSymm (.eqRefl _)
    (mul_le_mul_left (stage (tailIndex zero k g) k g) (unit_monotone (mul_le_mul_left s h)))

private theorem principal_growth (s g : PTm n) :
    Γ ⊢[PRAAx] le (momentCutoff s g zero) (momentCutoff zero g zero*unit (s*degree g)) := by
  let R := rate g zero
  let C := binaryLength (two*(mass g zero*R))
  have ht : Γ ⊢[PRAAx] succ (succ s)+C ≐ (succ (succ zero)+C)+s := by ipra_ring
  have eq := (congrAp2 powF (congrMul ht (.eqRefl R)) (.eqRefl two)).eqTrans
    (cutoff_shift R (succ (succ zero)+C) s)
  exact le_congr eq.eqSymm (.eqRefl _)
    (mul_le_mul_left (momentCutoff zero g zero) (unit_monotone (mul_le_mul_left s (rate_le_degree g))))

/-- The actual cutoff is at most its precision-zero value times one
fixed power of the dyadic precision, at every positive-gap denominator. -/
theorem finite_cutoff_le_at_precision (s g : PTm n) :
    Γ ⊢[PRAAx] le (finiteCutoff s g) (finiteCutoff zero g*unit (s*degree g)) := by
  let D := degree g
  let u := unit (s*D)
  let M := minimumCutoff g zero (unit zero)
  let A := stage (tailIndex zero zero g) zero g
  let B := stage (tailIndex zero (succ zero) g) (succ zero) g
  let P := momentCutoff zero g zero
  have hRate : Γ ⊢[PRAAx] le (stride zero g) (rate g zero) :=
    mul_le_mul_right g Common.one_le_two
  have hMin := minimum_growth (Γ := Γ) s g
  have hFirst := stage_growth s g zero (le_trans hRate (rate_le_degree g))
  have hNext := stage_growth (Γ := Γ) s g (succ zero) (rate_le_degree g)
  have hEnd := principal_growth (Γ := Γ) s g
  have left : Γ ⊢[PRAAx] finiteCutoff s g ≐
      minimumCutoff g zero (unit s)+
        (stage (tailIndex s zero g) zero g+stage (tailIndex s (succ zero) g) (succ zero) g)+
        momentCutoff s g zero :=
    congrAdd (named_cutoff_order_zero s g) (.eqRefl _)
  have right : Γ ⊢[PRAAx] M*u+(A*u+B*u)+P*u ≐ finiteCutoff zero g*u :=
    (show Γ ⊢[PRAAx] M*u+(A*u+B*u)+P*u ≐ (M+(A+B)+P)*u from by ipra_ring).eqTrans
      (congrMul (congrAdd (named_cutoff_order_zero zero g).eqSymm (.eqRefl _)) (.eqRefl _))
  exact le_congr left.eqSymm right (add_le_add₂ (add_le_add₂ hMin (add_le_add₂ hFirst hNext)) hEnd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFixedGapCutoffGrowth
