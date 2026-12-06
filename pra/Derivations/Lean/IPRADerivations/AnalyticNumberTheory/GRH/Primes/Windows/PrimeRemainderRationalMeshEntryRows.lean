import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalMeshEntryTransport
import IPRADerivations.Core.BinderTactics

/-! Every integer in the original active cutoff has the same explicit
entry allowance at an independently paid rational mesh vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshEntryRows

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded subst_qsub)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRootSchedule (subst_binaryLength)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderDirectTwistedFubini (subst_parameters)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRationalActiveFold (observedInput observedRows)
open PrimeRemainderRationalActiveFoldTerminal (entryInput entryRows subst_entryInput)
open PrimeRemainderRationalActiveMeshEntry (terminal_free_entry_on_mesh)
open PrimeRemainderRationalMeshEntryTransport
  (shift_coarseEntryPrice shift_node_gap shift_twist_phase shift_observed_input shift_entry_error)
open PrimeRemainderRationalEntrySchedule (coarseEntryPrice entryError rootPrice)
open PrimeRemainderRationalRateGap (coarseGap nodeGapCost)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (subst_weightData)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

/-- The checked pointwise entry theorem supplies the actual bounded
comparison consumed by the finite summation on the original cutoff. -/
theorem entry_rows_at_mesh (o : Observation) (U V : PTm 1) (data : SmoothingData)
    (x Q j G K c l r C : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt o.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (hG : Γ ⊢[PRAAx] le (scalarAt o.length x) (scalarAt o.grid.denominator x*G))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hC : Γ ⊢[PRAAx] le (scalarAt data.cutoff x) C)
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ GammaEulerConstantName.mesh l)
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*C) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*C))) (scalarAt data.horizon x)) :
    let a := scalarAt o.grid.scale x
    let S := scalarAt o.grid.denominator x
    let u := scalarAt U x
    let v := scalarAt V x
    let q := scalarAt data.modulus x
    let d := scalarAt data.twist x
    let A := pw a (num 3)
    let b := A*Q
    let m := Q+A*j
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let E := nodeGapCost A j
    (Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint u v)) (radiusPoint m Q) E S) →
    (Γ ⊢[PRAAx] le (coarseEntryPrice A Q j G r) (succ S)) →
    (Γ ⊢[PRAAx] le (rootPrice b C r) (unit K)) →
    (Γ ⊢[PRAAx] le (A*unit r) (succ S)) →
    (Γ ⊢[PRAAx] distanceBounded
      (radiusPoint (monus v u*pw (succ S) A) (monus (v*pw (succ S) A) (u*pw S A)))
      (radiusPoint m (b+m)) one (unit r)) →
    (Γ ⊢[PRAAx] le one q) →
    (Γ ⊢[PRAAx] Primes.prime d) → (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le (twistPhaseClock d r) c) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q r)) c) →
    (Γ ⊢[PRAAx] termsDistance (entryRows o.grid o.length U V data) observedRows X
      (entryInput data x) (observedInput q d c l K b m) (entryError C) (unit r)) := by
  intro a S u v q d A b m X E gap mesPrice rootPay posPrice negative hq hd ho hc hPhase hColumn
  ipra_enter [hi] with [ha,hS,hN,hQ,hV,huv,hG,hX,hC,hM,mesh,hL,hCheb,hq,ho] using
    [termsDistance,subst_scalarAt,q,d,GammaEulerConstantName.subst_mesh,subst_unit,
      PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,pw,subst_ap2,par]
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
  let y := Syn.shift x
  have readX : Syn.shift X = scalarAt (lastCutoff o.grid (pred o.length)) y := subst_scalarAt _ _ _
  have inside : Δ ⊢[PRAAx] lt i (scalarAt (lastCutoff o.grid (pred o.length)) y) := by
    rw [← readX]
    exact hi
  have readD : Syn.shift d = scalarAt data.twist y := subst_scalarAt _ _ _
  have readQ : Syn.shift q = scalarAt data.modulus y := subst_scalarAt _ _ _
  have readS : Syn.shift S = scalarAt o.grid.denominator y := subst_scalarAt _ _ _
  have readA : Syn.shift A = pw (scalarAt o.grid.scale y) (num 3) := by
    simp only [A,a,y,Syn.shift,subst_scalarAt,PTm.subst_num,pw,subst_ap2]
  have prime : Δ ⊢[PRAAx] Primes.prime (scalarAt data.twist y) :=
    readD ▸ (LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hd).wk (ψ := lt i (Syn.shift X))
  have coprime : Δ ⊢[PRAAx] gcd (scalarAt data.modulus y) (scalarAt data.twist y) ≐ one :=
    readD ▸ readQ ▸ (Gcd.shift_coprime hc).wk (ψ := lt i (Syn.shift X))
  have phase : Δ ⊢[PRAAx] le (Syn.shift (twistPhaseClock d r)) (Syn.shift c) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_le] using hPhase.shift.wk (ψ := lt i (Syn.shift X))
  rw [shift_twist_phase,readD] at phase
  have coarse : Δ ⊢[PRAAx] le (Syn.shift (coarseEntryPrice A Q j G r)) (succ (Syn.shift S)) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_succ] using mesPrice.shift.wk (ψ := lt i (Syn.shift X))
  rw [shift_coarseEntryPrice,readA,readS] at coarse
  have row := terminal_free_entry_on_mesh (Γ := Δ) o U V data y i (Syn.shift Q) (Syn.shift m)
    (Syn.shift E) (Syn.shift G) (Syn.shift K) (Syn.shift c) (Syn.shift l) (Syn.shift r) (Syn.shift C)
    ha hS hN hQ hV huv hG inside hX hC hM mesh hL hCheb
  have mRead : Syn.shift m = Syn.shift Q+pw (scalarAt o.grid.scale y) (num 3)*Syn.shift j := by
    simp only [m,A,a,y,Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_num,subst_ap2,subst_scalarAt,pw]
  have eRead : Syn.shift E = nodeGapCost (pw (scalarAt o.grid.scale y) (num 3)) (Syn.shift j) := by
    rw [show Syn.shift E = nodeGapCost (Syn.shift A) (Syn.shift j) from shift_node_gap A j]
    simp only [A,a,y,Syn.shift,PTm.subst_num,subst_ap2,subst_scalarAt,pw]
  have localGap : Δ ⊢[PRAAx] distanceBounded
      (coarseGap (scalarAt o.grid.denominator y) (radiusPoint (scalarAt U y) (scalarAt V y)))
      (radiusPoint (Syn.shift m) (Syn.shift Q)) (Syn.shift E) (scalarAt o.grid.denominator y) := by
    simpa only [Δ,y,S,u,v,Fm.shift,Syn.shift,subst_scalarAt,subst_distanceBounded,subst_radiusPoint,
      coarseGap,subst_qmul,subst_qsub,GaussianRationalReciprocal.subst_qone,PTm.subst_succ,PTm.subst_zero]
      using gap.shift.wk (ψ := lt i (Syn.shift X))
  have rootOK : Δ ⊢[PRAAx] le (rootPrice (pw (scalarAt o.grid.scale y) (num 3)*Syn.shift Q)
      (Syn.shift C) (Syn.shift r)) (unit (Syn.shift K)) := by
    simpa only [Fm.shift,subst_le,rootPrice,b,A,a,y,Syn.shift,subst_scalarAt,subst_unit,
      PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw] using rootPay.shift.wk
  have positive : Δ ⊢[PRAAx] le (pw (scalarAt o.grid.scale y) (num 3)*unit (Syn.shift r))
      (succ (scalarAt o.grid.denominator y)) := by
    simpa only [Fm.shift,subst_le,A,a,S,y,Syn.shift,subst_scalarAt,subst_unit,PTm.subst_mul,PTm.subst_num,
      PTm.subst_succ,subst_ap2,pw] using posPrice.shift.wk
  let u' := scalarAt U y
  let v' := scalarAt V y
  let S' := scalarAt o.grid.denominator y
  let A' := pw (scalarAt o.grid.scale y) (num 3)
  let b' := A'*Syn.shift Q
  have negNear : Δ ⊢[PRAAx] distanceBounded
      (radiusPoint (monus v' u'*pw (succ S') A') (monus (v'*pw (succ S') A') (u'*pw S' A')))
        (radiusPoint (Syn.shift m) (b'+Syn.shift m)) one (unit (Syn.shift r)) := by
    simpa only [u',v',S',A',b',u,v,S,A,a,b,y,Fm.shift,Syn.shift,subst_scalarAt,subst_distanceBounded,
      subst_radiusPoint,subst_unit,PTm.subst_monus,PTm.subst_mul,PTm.subst_add,PTm.subst_num,
      PTm.subst_succ,PTm.subst_zero,subst_ap2,pw] using negative.shift.wk
  have column : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (scalarAt data.modulus y)
      (Syn.shift r))) (Syn.shift c) := by
    simpa only [Fm.shift,subst_le,subst_phasePrecisionFloor,subst_relativeColumnPrecision,q,y,Syn.shift,subst_scalarAt]
      using hColumn.shift.wk
  have done := row localGap (by simpa only [mRead,eRead,coarseEntryPrice,rootPrice] using coarse)
    rootOK positive negNear hq prime ho coprime phase column
  change Δ ⊢[PRAAx] distanceBounded
    (inst2 (entryRows o.grid o.length U V data) i (entryInput data y))
    (inst2 observedRows i (Syn.shift (observedInput q d c l K b m))) (Syn.shift (entryError C)) (unit (Syn.shift r))
  rw [shift_observed_input,shift_entry_error]
  simpa only [Δ,i,y,q,d,b,A,a,entryError,Syn.shift,subst_scalarAt,subst_entryInput,subst_unit,
    PTm.subst_mul,PTm.subst_num,subst_ap2,pw] using done

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshEntryRows
