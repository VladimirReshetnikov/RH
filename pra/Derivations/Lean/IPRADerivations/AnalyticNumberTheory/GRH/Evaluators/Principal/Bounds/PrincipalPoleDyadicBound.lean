import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedBandSchedule

/-! The actual unrestricted regularized principal prefix has a
uniform bound for any finite cutoff change after a small initial head. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qadd subst_qadd)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRootSchedule (binaryLength)
open PrincipalDyadicVariationBudget (weight pathRows subst_pathRows)
open PrincipalMeanFreeDyadicBound (scale clipped adjacent_of_shell dyadic_path_bound)
open PrincipalMeanFreePrefix (baseRegularized regularizingFactor)
open PrincipalRegularizedBandSchedule (windowBudget subst_windowBudget sharp_shell subst_coordinate subst_rawClock)
open PrincipalZetaBoundaryBand (subst_baseRegularized subst_regularizingFactor)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def state (M V K p a b tpos tneg den A z i : PTm n) : PTm n :=
  baseRegularized (clipped M V i) K p a b tpos tneg den A z

ipra_subst state [PrincipalMeanFreeDyadicBound.subst_clipped]

private theorem cutoff_eq (K p a b tpos tneg den A z : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] baseRegularized U K p a b tpos tneg den A z ≐ baseRegularized V K p a b tpos tneg den A z := by
  ipra_congr (baseRegularized (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) : PTm 10) with [h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
      .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]

private theorem step (M V K p a b tpos tneg den A z B d J i : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le (num 10*B) V)
    (hB0 : Γ ⊢[PRAAx] le (num 8) B) (hD : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hden : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hp0 : Γ ⊢[PRAAx] le (num 3) p)
    (hp : Γ ⊢[PRAAx] le (num 4*windowBudget one M a b tpos tneg den B J) (unit p))
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] distanceBounded (state M V K p a b tpos tneg den A z (succ i))
      (state M V K p a b tpos tneg den A z i)
      ((num 5*(B*B)+one)*weight d J i) (two*unit J) :=
  adjacent_of_shell (fun U => baseRegularized U K p a b tpos tneg den A z)
    (fun h => cutoff_eq K p a b tpos tneg den A z h)
    M V d J i (num 5*(B*B)+one) hV hD hi fun _ lSmall endLe htB VH hTJ =>
      sharp_shell (scale V i) (monus (clipped M V (succ i)) (scale V i)) M K p a b tpos tneg den A z B d (quo i d) J
        htB (le_trans hB.wk VH) hB0.wk lSmall endLe hTJ hs.wk hz.wk hden.wk hb.wk hab.wk hK.wk hp0.wk hp.wk

private def stateData (M V K p a b tpos tneg den A z : PTm n) : PTm n :=
  pack ![M,V,K,p,a,b,tpos,tneg,den,A,z]

ipra_subst stateData [subst_pack]

private def stateBody : PTm 2 :=
  let f (i : Fin 11) := at1 (projections 11 i) (var 1 : PTm 2)
  state (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (var 0)

private theorem state_at (M V K p a b tpos tneg den A z i : PTm n) :
    Γ ⊢[PRAAx] inst2 stateBody i (stateData M V K p a b tpos tneg den A z) ≐ state M V K p a b tpos tneg den A z i := by
  let xs : Fin 11 → PTm n := ![M,V,K,p,a,b,tpos,tneg,den,A,z]
  have f (j : Fin 11) : Γ ⊢[PRAAx] at1 (projections 11 j) (pack xs) ≐ xs j := projections_pack xs j
  simp only [stateBody, inst2, subst_state, at1_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (state (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    (var 9) (var 10) (var 11) : PTm 12) with [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,.eqRefl i] using [stateData,xs]

/-- The bound is uniform even when the literal cutoff is much larger
than its initial head and the real part is as small as (1/d). -/
theorem finite_tail (M V K p a b tpos tneg den A z B d : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M) (hB : Γ ⊢[PRAAx] le (num 10*B) V)
    (hB0 : Γ ⊢[PRAAx] le (num 8) B) (hD : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hden : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hp0 : Γ ⊢[PRAAx] le (num 3) p)
    (hp : Γ ⊢[PRAAx] le (num 4*windowBudget one M a b tpos tneg den B (binaryLength M)) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized M K p a b tpos tneg den A z)
      (baseRegularized V K p a b tpos tneg den A z) (d*(num 5*(B*B)+one)) one := by
  let J := binaryLength M
  let x := stateData M V K p a b tpos tneg den A z
  let C := num 5*(B*B)+one
  have rows : Γ ⊢[PRAAx] pathRows stateBody x d J C := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh J) :: Γ.map Fm.shift
    have hB' : Δ ⊢[PRAAx] le (num 10*sh B) (sh V) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hB.shift.wk
    have hB0' : Δ ⊢[PRAAx] le (num 8) (sh B) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hB0.shift.wk
    have hs' : Δ ⊢[PRAAx] bounded (coordinate (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) (sh B) one := by
      simpa [Δ,sh,Fm.shift,Syn.shift,subst_coordinate] using hs.shift.wk
    have hz' : Δ ⊢[PRAAx] qadd (regularizingFactor (sh A) (sh z)) qone ≐ coordinate (sh a) (sh b) (sh tpos) (sh tneg) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_qadd,subst_regularizingFactor,
        subst_qone,subst_coordinate] using hz.shift.wk
    have hab' : Δ ⊢[PRAAx] le (sh b) (sh d*sh a) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hab.shift.wk
    have hK' : Δ ⊢[PRAAx] le (rawClock (sh p) (sh b)) (sh K) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_rawClock] using hK.shift.wk
    have hp0' : Δ ⊢[PRAAx] le (num 3) (sh p) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp0.shift.wk
    have hp' : Δ ⊢[PRAAx] le (num 4*windowBudget one (sh M) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh B) (sh J))
        (unit (sh p)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,J,subst_le,subst_windowBudget,subst_unit,PTm.subst_mul,
        PTm.subst_num,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.wk
    have next := step (sh M) (sh V) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh A)
      (sh z) (sh B) (sh d) (sh J) i (Order.shift_one_le hV).wk hB' hB0' (Order.shift_one_le hD).wk hs' hz'
      (Order.shift_one_le hden).wk (Order.shift_one_le hb).wk hab' hK' hp0' hp' (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh J))
    have u := state_at (Γ := Δ) (sh M) (sh V) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh A) (sh z) i
    have v := state_at (Γ := Δ) (sh M) (sh V) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh A) (sh z) (succ i)
    simpa only [Δ,i,sh,Syn.shift,x,C,subst_stateData,PTm.subst_mul,PTm.subst_num,PTm.subst_add,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using distance_congr v.eqSymm u.eqSymm (.eqRefl _) (.eqRefl _) next
  exact dyadic_path_bound (fun U => baseRegularized U K p a b tpos tneg den A z)
    (fun h => cutoff_eq K p a b tpos tneg den A z h) stateBody x M V d C hV hVM hD
    (state_at (Γ := Γ) M V K p a b tpos tneg den A z zero)
    (state_at (Γ := Γ) M V K p a b tpos tneg den A z J) rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleDyadicBound
