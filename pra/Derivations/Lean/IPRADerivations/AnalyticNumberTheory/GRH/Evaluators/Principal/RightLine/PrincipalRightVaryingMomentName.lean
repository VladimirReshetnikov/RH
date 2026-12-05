import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingLogTail

/-! The actual principal Euler moment at a fixed positive rational gap
has a primitive-recursive name, with an independent original finite
cutoff and original observation clock comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingMomentName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den distance_triangle_same
  distance_congr distance_symmetric distance_from_later_observations)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_correct binary_length_minimal)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRationalPowerDifference (budget)
open GaussianDyadicRowTail (cutoff subst_cutoff)
open RetainedVaryingEulerLogTail (rate mass subst_rate subst_mass)
open GaussianRationalHorner (positive_product)
open PrincipalRightVaryingLogTail (weighted_tail_at_gap)
open PrincipalRightVaryingMomentRetiming (eulerPrefix subst_eulerPrefix rowBudget subst_rowBudget prefix_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tailCost (b k : PTm n) : PTm n := two*(mass b k*rate b k)

ipra_subst tailCost [subst_mass,subst_rate,two,one,PTm.subst_succ,PTm.subst_zero]

private def tailIndex (r b k : PTm n) : PTm n := succ (succ r)+binaryLength (tailCost b k)

ipra_subst tailIndex [subst_tailCost,subst_binaryLength,PTm.subst_succ]

private def logBound (r b k : PTm n) : PTm n := tailIndex r b k*rate b k

ipra_subst logBound [subst_tailIndex,subst_rate]

/-- An original cutoff that pays the fixed-gap tail for the requested
Euler moment. -/
def momentCutoff (r b k : PTm n) : PTm n := cutoff (rate b k) (tailIndex r b k)

ipra_subst momentCutoff [subst_cutoff,subst_rate,subst_tailIndex]

/-- The original harmonic, root and phase precision required at the
finite comparison cutoff. -/
def momentClock (r b k : PTm n) : PTm n :=
  succ (succ r)+binaryLength (momentCutoff r b k*rowBudget (logBound r b k) k)

ipra_subst momentClock [subst_momentCutoff,subst_binaryLength,subst_rowBudget,subst_logBound,PTm.subst_succ]

def sample (r q a b u v den k : PTm n) : PTm n :=
  let c := momentClock r b k
  eulerPrefix q c c c a b u v den (momentCutoff r b k) k

ipra_subst sample [subst_momentClock,subst_momentCutoff,subst_eulerPrefix]

private theorem binary_mono {X Y : PTm n} (h : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] le (binaryLength X) (binaryLength Y) := by
  refine (lt_or_le (binaryLength Y) (binaryLength X)).orE ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal X (binaryLength Y) Prf.hyp0)
    (le_trans h.wk (binary_length_correct Y).andE₁))

private theorem budget_mono {B B' : PTm n} (k : PTm n) (h : Γ ⊢[PRAAx] le B B') :
    Γ ⊢[PRAAx] le (rowBudget B k) (rowBudget B' k) := by
  have pow := pw_le_pw (pred k) h
  have pow' := pw_le_pw k h
  unfold rowBudget budget
  exact add_le_add₂
    (Common.mul_le_mul (mul_le_mul_right _ (mul_le_mul_left _ pow)) (mul_le_mul_right _ h))
    (Common.mul_le_mul pow' (add_le_add_left _ (mul_le_mul_right _ h)))

private theorem log_bound_mono (r s b d k : PTm n)
    (hrs : Γ ⊢[PRAAx] le r s) (hdb : Γ ⊢[PRAAx] le d b) :
    Γ ⊢[PRAAx] le (logBound r d k) (logBound s b k) := by
  have hRate : Γ ⊢[PRAAx] le (rate d k) (rate b k) := mul_le_mul_left (succ (succ k)) hdb
  have hMass : Γ ⊢[PRAAx] le (mass d k) (mass b k) :=
    mul_le_mul_right (num 17) (pw_le_pw (succ k) hRate)
  have hTail : Γ ⊢[PRAAx] le (tailCost d k) (tailCost b k) :=
    mul_le_mul_left two (Common.mul_le_mul hMass hRate)
  have hIndex : Γ ⊢[PRAAx] le (tailIndex r d k) (tailIndex s b k) :=
    add_le_add₂ (Order.succ_le_succ (Order.succ_le_succ hrs)) (binary_mono hTail)
  exact Common.mul_le_mul hIndex hRate

theorem moment_cutoff_mono_at_gap (r s b d k : PTm n)
    (hrs : Γ ⊢[PRAAx] le r s) (hdb : Γ ⊢[PRAAx] le d b) :
    Γ ⊢[PRAAx] le (momentCutoff r d k) (momentCutoff s b k) :=
  unit_monotone (log_bound_mono r s b d k hrs hdb)

theorem moment_clock_mono_at_gap (r s b d k : PTm n)
    (hrs : Γ ⊢[PRAAx] le r s) (hdb : Γ ⊢[PRAAx] le d b) :
    Γ ⊢[PRAAx] le (momentClock r d k) (momentClock s b k) :=
  add_le_add₂ (Order.succ_le_succ (Order.succ_le_succ hrs))
    (binary_mono (Common.mul_le_mul (moment_cutoff_mono_at_gap r s b d k hrs hdb)
      (budget_mono k (log_bound_mono r s b d k hrs hdb))))

theorem moment_cutoff_mono (r s b k : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (momentCutoff r b k) (momentCutoff s b k) :=
  moment_cutoff_mono_at_gap r s b b k h (le_refl b)

theorem moment_clock_mono (r s b k : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (momentClock r b k) (momentClock s b k) :=
  moment_clock_mono_at_gap r s b b k h (le_refl b)

private theorem paid {x y : PTm n} (A r : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded x y A (unit (r+binaryLength A))) :
    Γ ⊢[PRAAx] distanceBounded x y one (unit r) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget A r)) h

private theorem join_half {x y z : PTm n} (r : PTm n)
    (h₁ : Γ ⊢[PRAAx] distanceBounded x y one (unit (succ r)))
    (h₂ : Γ ⊢[PRAAx] distanceBounded y z one (unit (succ r))) :
    Γ ⊢[PRAAx] distanceBounded x z one (unit r) := by
  have h := distance_triangle_same _ _ _ _ _ _ (unit_positive (succ r)) h₁ h₂
  have price : Γ ⊢[PRAAx] (one+one)*unit r ≐ one*unit (succ r) :=
    (congrMul (succ_eq_add_one one).eqSymm (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans ((pw_succ two r).eqSymm.eqTrans (one_mul _).eqSymm))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_of_eq_add (d := zero) (price.eqSymm.eqTrans (add_zero _).eqSymm)) h

private def gapSample (r q a b d u v den k : PTm n) : PTm n :=
  let c := momentClock r d k
  eulerPrefix q c c c a b u v den (momentCutoff r d k) k

private theorem point_strict_from_gap {a b d : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d)) : Γ ⊢[PRAAx] lt b a := by
  have strict : Γ ⊢[PRAAx] lt (b*d) (succ d*b) :=
    lt_congr (mul_comm d b) (.eqRefl _) (Order.mul_lt_mul_right hb (le_refl (succ d)))
  exact Order.lt_of_mul_lt_mul_right (lt_of_lt_of_le strict hGap)

private theorem prefix_against_gap_sample (r q l K p a b d u v den M k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d)) (hden : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (momentCutoff r d k) M)
    (hl : Γ ⊢[PRAAx] le (momentClock r d k) l)
    (hK : Γ ⊢[PRAAx] le (momentClock r d k) K)
    (hp : Γ ⊢[PRAAx] le (momentClock r d k) p) :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q l K p a b u v den M k) (gapSample r q a b d u v den k)
      one (unit (succ r)) := by
  let X := momentCutoff r d k
  let c := momentClock r d k
  let B := logBound r d k
  have tail := weighted_tail_at_gap true q l K p a b d u v den k k zero M (tailIndex r d k) hb hd hGap hden
    (le_refl k) (zero_le _) hM
  have logCap : Γ ⊢[PRAAx] le X (unit B) := le_refl _
  have retimed := prefix_later q c l c K c p a b u v den X B k c logCap hb (le_of_lt (point_strict_from_gap hb hGap)) hden
    (.andI (.andI (le_refl _) hl) (.andI (.andI (le_refl _) hK) (.andI (le_refl _) hp)))
  exact join_half (succ r) (paid (tailCost d k) (succ (succ r)) tail)
    (paid (X*rowBudget B k) (succ (succ r)) retimed)

/-- An arbitrary later original finite prefix compares to the computed
moment sample without comparing the terminal clocks or cutoffs. -/
theorem prefix_against_sample (r q l K p a b u v den M k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (momentCutoff r b k) M)
    (hl : Γ ⊢[PRAAx] le (momentClock r b k) l)
    (hK : Γ ⊢[PRAAx] le (momentClock r b k) K)
    (hp : Γ ⊢[PRAAx] le (momentClock r b k) p) :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q l K p a b u v den M k) (sample r q a b u v den k)
      one (unit (succ r)) :=
  prefix_against_gap_sample r q l K p a b b u v den M k hb hb (mul_le_mul_right b ha) hden hM hl hK hp

theorem later_sample (r s q a b u v den k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (sample s q a b u v den k) (sample r q a b u v den k) one (unit r) := by
  have c := moment_clock_mono r s b k hrs
  exact distance_radius_mono_den (unit_positive r) (unit_monotone (le_succ_self r))
    (prefix_against_sample r q _ _ _ a b u v den _ k hb ha hden (moment_cutoff_mono r s b k hrs) c c c)

def input (q a b u v den k : PTm n) : PTm n := pack ![q,a,b,u,v,den,k]

ipra_subst input [subst_pack]

private def field (j : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 j) x

private theorem subst_field {m : ℕ} (j : Fin 7) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def packed (r x : PTm n) : PTm n :=
  sample r (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x)

ipra_subst packed [subst_field,subst_sample]

/-- A primitive-recursive name program for the actual principal moment
at a rational strict-right real coordinate. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem sample_at (r q a b u v den k : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF r (input q a b u v den k) ≐ sample r q a b u v den k := by
  let xs : Fin 7 → PTm n := ![q,a,b,u,v,den,k]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 nameF r x ≐ packed r x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![r,x]
  have get (j : Fin 7) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  have read : Γ ⊢[PRAAx] packed r x ≐ sample r (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl r,get 0,get 1,get 2,get 3,get 4,get 5,get 6] using [subst_sample]
  exact run.eqTrans (by simpa [xs] using read)

/-- An independently chosen original finite cutoff and later clocks
approximate the ordinary principal Euler moment name at this point. -/
theorem prefix_against_name (r s q l K p a b u v den M k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hrs : Γ ⊢[PRAAx] le r s) (hM : Γ ⊢[PRAAx] le (momentCutoff r b k) M)
    (hl : Γ ⊢[PRAAx] le (momentClock r b k) l)
    (hK : Γ ⊢[PRAAx] le (momentClock r b k) K)
    (hp : Γ ⊢[PRAAx] le (momentClock r b k) p) :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q l K p a b u v den M k) (ap2 nameF s (input q a b u v den k))
      one (unit r) := by
  have c := moment_clock_mono r s b k hrs
  have named := prefix_against_sample r q _ _ _ a b u v den _ k hb ha hden (moment_cutoff_mono r s b k hrs) c c c
  exact distance_congr (.eqRefl _) (sample_at s q a b u v den k).eqSymm (.eqRefl _) (.eqRefl _)
    (join_half r (prefix_against_sample r q l K p a b u v den M k hb ha hden hM hl hK hp)
      (distance_symmetric _ _ _ _ (unit_positive (succ r)) named))

/-- A sufficient stage of the unchanged principal Euler name for an
independent observation made at a fixed gap with scale d. -/
def nameStageAtGap (r d k : PTm n) : PTm n :=
  maximum (binaryLength (momentCutoff r d k)) (momentClock r d k)

private theorem sample_cutoff_large (s b k : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (unit s) (momentCutoff s b k) := by
  have hrate : Γ ⊢[PRAAx] le one (rate b k) := positive_product _ _ (Common.one_le_succ _) hb
  have hidx : Γ ⊢[PRAAx] le s (tailIndex s b k) :=
    le_trans (le_trans (le_succ_self _) (le_succ_self _)) (le_add_right _ _)
  exact unit_monotone (le_trans hidx (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (tailIndex s b k) hrate)))

private theorem sample_clock_large (s b k : PTm n) : Γ ⊢[PRAAx] le s (momentClock s b k) :=
  le_trans (le_trans (le_succ_self _) (le_succ_self _)) (le_add_right _ _)

/-- Compare the unchanged principal Euler name to an independent
original observation on a fixed gap. The comparison cutoff and floors
are uniform as the literal rational denominator changes. -/
theorem prefix_against_name_at_gap (r s q l K p a b d u v den M k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d)) (hden : Γ ⊢[PRAAx] le one den)
    (hs : Γ ⊢[PRAAx] le (nameStageAtGap r d k) s) (hM : Γ ⊢[PRAAx] le (momentCutoff r d k) M)
    (hl : Γ ⊢[PRAAx] le (momentClock r d k) l)
    (hK : Γ ⊢[PRAAx] le (momentClock r d k) K)
    (hp : Γ ⊢[PRAAx] le (momentClock r d k) p) :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q l K p a b u v den M k) (ap2 nameF s (input q a b u v den k))
      one (unit r) := by
  have hSampleCutoff : Γ ⊢[PRAAx] le (momentCutoff r d k) (momentCutoff s b k) :=
    le_trans (binary_length_correct (momentCutoff r d k)).andE₁
      (le_trans (unit_monotone (le_trans (maximum_left _ _) hs)) (sample_cutoff_large s b k hb))
  have hSampleClock : Γ ⊢[PRAAx] le (momentClock r d k) (momentClock s b k) :=
    le_trans (le_trans (maximum_right _ _) hs) (sample_clock_large s b k)
  have named := prefix_against_gap_sample r q _ _ _ a b d u v den _ k hb hd hGap hden
    hSampleCutoff hSampleClock hSampleClock hSampleClock
  exact distance_congr (.eqRefl _) (sample_at s q a b u v den k).eqSymm (.eqRefl _) (.eqRefl _)
    (join_half r (prefix_against_gap_sample r q l K p a b d u v den M k hb hd hGap hden hM hl hK hp)
      (distance_symmetric _ _ _ _ (unit_positive (succ r)) named))

/-- The unchanged later sample already pays the shorter fixed-gap
cutoff and clocks when that gap denominator is at most the rational denominator. -/
theorem prefix_against_name_at_smaller_gap (r s q l K p a b d u v den M k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hdb : Γ ⊢[PRAAx] le d b)
    (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d)) (hden : Γ ⊢[PRAAx] le one den)
    (hs : Γ ⊢[PRAAx] le r s) (hM : Γ ⊢[PRAAx] le (momentCutoff r d k) M)
    (hl : Γ ⊢[PRAAx] le (momentClock r d k) l)
    (hK : Γ ⊢[PRAAx] le (momentClock r d k) K)
    (hp : Γ ⊢[PRAAx] le (momentClock r d k) p) :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q l K p a b u v den M k) (ap2 nameF s (input q a b u v den k))
      one (unit r) := by
  have hSampleCutoff := moment_cutoff_mono_at_gap r s b d k hs hdb
  have hSampleClock := moment_clock_mono_at_gap r s b d k hs hdb
  have named := prefix_against_gap_sample r q _ _ _ a b d u v den _ k hb hd hGap hden
    hSampleCutoff hSampleClock hSampleClock hSampleClock
  exact distance_congr (.eqRefl _) (sample_at s q a b u v den k).eqSymm (.eqRefl _) (.eqRefl _)
    (join_half r (prefix_against_gap_sample r q l K p a b d u v den M k hb hd hGap hden hM hl hK hp)
      (distance_symmetric _ _ _ _ (unit_positive (succ r)) named))

/-- The generated original Euler observations form a Gaussian name at
every strictly right rational real part. -/
theorem name_pointCN (q a b u v den k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] pointCN nameF (input q a b u v den k) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let r : PTm (n+2) := var 1
  let s : PTm (n+2) := var 0
  have hb' : Δ ⊢[PRAAx] le one (sh b) := Order.shift_one_le (Order.shift_one_le hb)
  have ha' : Δ ⊢[PRAAx] lt (sh b) (sh a) := Order.shift_lt (Order.shift_lt ha)
  have hd' : Δ ⊢[PRAAx] le one (sh den) := Order.shift_one_le (Order.shift_one_le hden)
  have both := distance_from_later_observations
    (sample r (sh q) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k))
    (sample s (sh q) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k)) r s
    (later_sample r s _ _ _ _ _ _ _ hb'.wk ha'.wk hd'.wk Prf.hyp0)
    (later_sample s r _ _ _ _ _ _ _ hb'.wk ha'.wk hd'.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,r,s,sh,Syn.shift,subst_input,Δ,GaussianEuclideanPointDistance.unit,GaussianCoefficientNameBounds.unit]
    using distance_congr (sample_at r (sh q) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k)).eqSymm
      (sample_at s (sh q) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k)).eqSymm (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingMomentName
