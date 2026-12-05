import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCofinal

/-! Gaussian names made of the original finite strict-right Euler heads.
Each observation pays all earlier requests for every order in its
triangular comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_from_later_observations)
open GaussianEuclideanDistanceName (pointCN)
open RetainedVaryingEulerLogRecurrence (jointCutoff jointClock subst_jointCutoff subst_jointClock
  namedCutoff namedClock subst_namedCutoff subst_namedClock)
open RetainedVaryingEulerLogStability (eulerHead subst_eulerHead)
open RetainedVaryingEulerLogCauchy (sampleData)
open RetainedVaryingEulerLogCofinal (observationIndex subst_observationIndex subst_sampleData cofinal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cutoffAt (r b k : PTm n) : PTm n :=
  jointCutoff (observationIndex r b k) b k

ipra_subst cutoffAt [subst_jointCutoff,subst_observationIndex]

private def clockAt (r X b k : PTm n) : PTm n :=
  jointClock (observationIndex r b k) X b k

ipra_subst clockAt [subst_jointClock,subst_observationIndex]

private def cutoffBody : PTm 2 := cutoffAt (var 0) (fstT (var 1)) (sndT (var 1))

private def clockBody : PTm 2 :=
  let z := var 1
  clockAt (var 0) (fstT z) (fstT (sndT z)) (sndT (sndT z))

/-- Pay the cutoff of every earlier precision request. -/
def cutoff (s b k : PTm n) : PTm n :=
  ap2 (sumF cutoffBody) (succ s) (pairT b k)

ipra_subst cutoff [subst_ap2,subst_pairT,PTm.subst_succ]

/-- At the selected cutoff, pay the clock of every earlier precision request. -/
def clock (s X b k : PTm n) : PTm n :=
  ap2 (sumF clockBody) (succ s) (pairT X (pairT b k))

ipra_subst clock [subst_ap2,subst_pairT,PTm.subst_succ]

theorem cutoff_pays (r s b k : PTm n) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (cutoffAt r b k) (cutoff s b k) := by
  have entry : Γ ⊢[PRAAx] inst2 cutoffBody r (pairT b k) ≐ cutoffAt r b k := by
    simp only [cutoffBody,inst2,subst_cutoffAt,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (cutoffAt (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl r,fst_pair b k,snd_pair b k] using [subst_cutoffAt]
  exact le_congr entry (.eqRefl _) (sum_term_le cutoffBody (x := pairT b k) (Order.lt_succ_of_le hrs))

theorem clock_pays (r s X b k : PTm n) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (clockAt r X b k) (clock s X b k) := by
  let z := pairT X (pairT b k)
  have tail : Γ ⊢[PRAAx] sndT z ≐ pairT b k := snd_pair X (pairT b k)
  have entry : Γ ⊢[PRAAx] inst2 clockBody r z ≐ clockAt r X b k := by
    simp only [clockBody,inst2,subst_clockAt,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (clockAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl r,fst_pair X _, (congrFst tail).eqTrans (fst_pair b k), (congrSnd tail).eqTrans (snd_pair b k)]
      using [subst_clockAt]
  exact le_congr entry (.eqRefl _) (sum_term_le clockBody (x := z) (Order.lt_succ_of_le hrs))

private def orderCutoffBody : PTm 2 :=
  cutoffAt (fstT (var 1)) (sndT (var 1)) (var 0)

private def orderClockBody : PTm 2 :=
  let z := var 1
  clockAt (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

/-- Include the strict-right Dirichlet recurrence cutoff and the
cofinal Euler cutoff of every output order up to k. -/
def orderCutoff (s b k : PTm n) : PTm n :=
  namedCutoff s b k+ap2 (sumF orderCutoffBody) (succ k) (pairT s b)

ipra_subst orderCutoff [subst_namedCutoff,subst_ap2,subst_pairT,PTm.subst_succ]

/-- Include the recurrence clock and the clocks of all necessary Euler
observations at the same original finite cutoff. -/
def orderClock (s X b k : PTm n) : PTm n :=
  namedClock s X b k+ap2 (sumF orderClockBody) (succ k) (pairT s (pairT X b))

ipra_subst orderClock [subst_namedClock,subst_ap2,subst_pairT,PTm.subst_succ]

theorem order_cutoff_pays (s b k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (cutoffAt s b j) (orderCutoff s b k) := by
  have entry : Γ ⊢[PRAAx] inst2 orderCutoffBody j (pairT s b) ≐ cutoffAt s b j := by
    simp only [orderCutoffBody,inst2,subst_cutoffAt,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (cutoffAt (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair s b,snd_pair s b,.eqRefl j] using [subst_cutoffAt]
  exact le_trans (le_congr entry (.eqRefl _)
    (sum_term_le orderCutoffBody (x := pairT s b) (Order.lt_succ_of_le hj))) (le_add_left _ _)

theorem order_clock_pays (s X b k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (clockAt s X b j) (orderClock s X b k) := by
  let z := pairT s (pairT X b)
  have tail : Γ ⊢[PRAAx] sndT z ≐ pairT X b := snd_pair s (pairT X b)
  have entry : Γ ⊢[PRAAx] inst2 orderClockBody j z ≐ clockAt s X b j := by
    simp only [orderClockBody,inst2,subst_clockAt,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (clockAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair s _, (congrFst tail).eqTrans (fst_pair X b), (congrSnd tail).eqTrans (snd_pair X b),.eqRefl j]
      using [subst_clockAt]
  exact le_trans (le_congr entry (.eqRefl _)
    (sum_term_le orderClockBody (x := z) (Order.lt_succ_of_le hj))) (le_add_left _ _)

def sample (s q o a b u v den floor k : PTm n) : PTm n :=
  let X := cutoff s b k
  let p := clock s X b k
  eulerHead k X p (sampleData q o a b u v den floor X p)

ipra_subst sample [subst_cutoff,subst_clock,subst_eulerHead,subst_sampleData]

theorem later_sample (s t q o a b u v den floor k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (sample t q o a b u v den floor k) (sample s q o a b u v den floor k) one (unit s) :=
  cofinal s q o a b u v den floor (cutoff t b k) (cutoff s b k) _ _ k hs
    (cutoff_pays s t b k hst) (cutoff_pays s s b k (le_refl _))
    (clock_pays s t (cutoff t b k) b k hst) (clock_pays s s (cutoff s b k) b k (le_refl _))

def data (q o a b u v den floor k : PTm n) : PTm n := pack ![q,o,a,b,u,v,den,floor,k]

ipra_subst data [subst_pack]

private def field (j : Fin 9) (x : PTm n) : PTm n := at1 (projections 9 j) x

private theorem subst_field {m : ℕ} (j : Fin 9) (f : Fin n → PTm m) (x : PTm n) :
    Syn.subst f (field j x) = field j (Syn.subst f x) := at1_subst _ _ _

private def packed (s x : PTm n) : PTm n :=
  sample s (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (field 7 x) (field 8 x)

ipra_subst packed [subst_field]

/-- A primitive-recursive program for the original strict-right Euler moment. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem sample_at (s q o a b u v den floor k : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q o a b u v den floor k) ≐ sample s q o a b u v den floor k := by
  let xs : Fin 9 → PTm n := ![q,o,a,b,u,v,den,floor,k]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have get (j : Fin 9) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  have read : Γ ⊢[PRAAx] packed s x ≐ sample s (xs 0) (xs 1) (xs 2) (xs 3)
      (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl s,get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8] using [subst_sample]
  exact run.eqTrans (by simpa [xs] using read)

/-- At any requested precision, compare a later named observation with
an independently chosen original finite cutoff and sufficiently late clock. -/
theorem prefix_against_name (r s q o a b u v den floor k X p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hrs : Γ ⊢[PRAAx] le r s)
    (hX : Γ ⊢[PRAAx] le (jointCutoff (observationIndex r b k) b k) X)
    (hp : Γ ⊢[PRAAx] le (jointClock (observationIndex r b k) X b k) p) :
    Γ ⊢[PRAAx] distanceBounded (eulerHead k X p (sampleData q o a b u v den floor X p))
      (ap2 nameF s (data q o a b u v den floor k)) one (unit r) := by
  have comparison := cofinal r q o a b u v den floor X (cutoff s b k) p (clock s (cutoff s b k) b k) k hs
    hX (cutoff_pays r s b k hrs) hp (clock_pays r s (cutoff s b k) b k hrs)
  exact distance_congr (.eqRefl _) (sample_at s q o a b u v den floor k).eqSymm (.eqRefl _) (.eqRefl _) comparison

/-- The original variable-order Euler head defines a regular
Gaussian name throughout the rational right half-plane. -/
theorem name_pointCN (q o a b u v den floor k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den) :
    Γ ⊢[PRAAx] pointCN nameF (data q o a b u v den floor k) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have hs' : Δ ⊢[PRAAx] RawCharacterFractionalLogName.source (sh q) (sh o) (sh a) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,RawCharacterFractionalLogName.subst_source] using hs.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh k))
    (sample t (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh k)) s t
    (later_sample s t _ _ _ _ _ _ _ _ _ hs'.wk Prf.hyp0)
    (later_sample t s _ _ _ _ _ _ _ _ _ hs'.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh k)).eqSymm
      (sample_at t (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh k)).eqSymm
      (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogName
