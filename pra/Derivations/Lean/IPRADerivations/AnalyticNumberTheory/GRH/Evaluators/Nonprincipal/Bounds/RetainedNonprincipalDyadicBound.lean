import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalShortShell

/-! # Finite dyadic summation for the original nonprincipal evaluator -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CorrectedCharacterWeightedTail (body data finiteValue subst_data)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (block count subst_block subst_count)
open PrincipalDyadicVariationBudget (weight pathRows)
open PrincipalMeanFreeDyadicBound (scale clipped subst_clipped adjacent_of_shell dyadic_path_bound)
open RetainedCharacterDyadicCycle (cycleSamplePrecision subst_cycleSamplePrecision)
open RetainedNonprincipalShortShell (corrected_short_shell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def correctedData (q ordinal u K p a b tpos tneg den : PTm n) : PTm n :=
  let A := entry (block q) ordinal
  data (sndT A) q (fstT A) (cycleSamplePrecision q u) K p a b tpos tneg den

ipra_subst correctedData [subst_data,subst_entry,subst_block,subst_cycleSamplePrecision]

private def state (M V q x i : PTm n) : PTm n :=
  sum body (q*clipped M V i) x

ipra_subst state [subst_sum]

private def stateData (M V q x : PTm n) : PTm n :=
  pairT M (pairT V (pairT q x))

ipra_subst stateData

private theorem state_congr (x : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] sum body U x ≐ sum body V x :=
  sum_index_congr body h (.eqRefl x)

private theorem adjacent (M V q ordinal u K p a b tpos tneg den R d J i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hV : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hi : Γ ⊢[PRAAx] lt i J) :
    let x := correctedData q ordinal u K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (state M V q x (succ i))
      (state M V q x i) ((two*q*(num 3*R+num 5))*weight d J i) (two*unit J) := by
  intro x
  refine adjacent_of_shell (fun U => sum body (q*U) x) (fun h => state_congr x (congrMul (.eqRefl q) h))
    M V d J i (two*q*(num 3*R+num 5)) hV hd' hi fun hM lSmall _ htB VB _ => ?_
  let t := quo i d
  let B := scale V i
  let L := monus (clipped M V (succ i)) B
  have shell := corrected_short_shell (q*B) L q ordinal u K p a b tpos tneg den R d t
    hq.wk ho.wk hu.wk hb.wk hab.wk hd.wk hR.wk (le_trans hRs.wk (mul_le_mul_left q VB))
    (le_trans htB (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq.wk)))
    (mul_le_mul_left q lSmall) (le_trans (mul_le_mul_left q hM) hp.wk)
  have half : (le B M :: Γ) ⊢[PRAAx] le (two*quo q two) q := Division.mul_quo_le (.eqRefl two)
  have cap : (le B M :: Γ) ⊢[PRAAx] le (num 66*quo q two) (num 64*q) := by
    ipra_le 33*sl half + 31*sl (zero_le q)
  refine distance_congr (state_congr x (mul_add q B L).eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  refine distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (Common.one_le_succ (num 31)) (unit_positive t))
    (positive_product _ _ Common.one_le_two (unit_positive t)) ?_ shell
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right ((num 3*R+num 5)*unit t) cap)

private def stateBody : PTm 2 :=
  state (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

private theorem state_at (M V q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 stateBody i (stateData M V q x) ≐ state M V q x i := by
  simp only [stateBody, inst2, subst_state, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let A := pairT q x
  let B := pairT V A
  have tail : Γ ⊢[PRAAx] sndT (stateData M V q x) ≐ B := snd_pair _ _
  have next := tail.sndE
  have head : Γ ⊢[PRAAx] fstT (stateData M V q x) ≐ M := fst_pair _ _
  ipra_congr (state (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [head,tail.fstE,next.fstE,next.sndE,.eqRefl i]

/-- Sum the original corrected nonprincipal short shells on the clipped
doubling path between the two aligned finite cutoffs. -/
theorem corrected_tail_bound (M V q ordinal u K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p)) :
    let A := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (finiteValue (q*M) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (finiteValue (q*V) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (d*(two*q*(num 3*R+num 5))) one := by
  intro A c
  let x := correctedData q ordinal u K p a b tpos tneg den
  let J := binaryLength M
  let z := stateData M V q x
  let C := two*q*(num 3*R+num 5)
  have rows : Γ ⊢[PRAAx] pathRows stateBody z d J C := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh J) :: Γ.map Fm.shift
    have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hR.shift.wk
    have rs : Δ ⊢[PRAAx] le (sh R) (sh q*sh V) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hRs.shift.wk
    have hab' : Δ ⊢[PRAAx] le (sh b) (sh d*sh a) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hab.shift.wk
    have hp' : Δ ⊢[PRAAx] le (sh q*sh M) (unit (sh p)) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hp.shift.wk
    have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
    have hu' : Δ ⊢[PRAAx] le (num 26) (sh u) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hu.shift.wk
    have step := adjacent (sh M) (sh V) (sh q) (sh ordinal) (sh u) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den)
      (sh R) (sh d) (sh J) i (Order.shift_one_le hq).wk ho' hu' (Order.shift_one_le hV).wk (Order.shift_one_le hb).wk
      hab' (Order.shift_one_le hd).wk (Order.shift_one_le hd').wk hR' rs hp' (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh J))
    let x' := correctedData (sh q) (sh ordinal) (sh u) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    have at0 := state_at (Γ := Δ) (sh M) (sh V) (sh q) x' i
    have at1 := state_at (Γ := Δ) (sh M) (sh V) (sh q) x' (succ i)
    simpa only [Δ,i,sh,Syn.shift,z,C,x,x',subst_stateData,subst_correctedData,PTm.subst_mul,PTm.subst_num,
      PTm.subst_add,PTm.subst_succ,PTm.subst_zero,two,one] using
      distance_congr at1.eqSymm at0.eqSymm (.eqRefl _) (.eqRefl _) step
  exact dyadic_path_bound (fun U => sum body (q*U) x) (fun h => state_congr x (congrMul (.eqRefl q) h))
    stateBody z M V d C hV hVM hd'
    (state_at (Γ := Γ) M V q x zero) (state_at (Γ := Γ) M V q x J) rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalDyadicBound
