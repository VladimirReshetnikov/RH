import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSupplyIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionIntervalGuards

/-! The original twist selector gives the progression divisibility.
Transport it and the full prime-supply cutoff to every packed
argument in the interval, leaving the old cofinal guard intact. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit subst_unit)
open NearRowsBlockGrid (agree_lift lift liftInputs cutoff_coordinate_at)
open NearRowsCofinal (cutoffCoordinate)
open NearRowsMeshTransfer (interval)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCofinalNearScale (nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (windowPower)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrimeWindowSupplyCofinal (cutoffWithSupply towerBase towerExponent)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHContourTailGrid (x)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SubstPairLemmas (subst_pair_scale_floor)

def supplyGuard (r : Request) (t : PTm 1) :=
  r.cofinalGuard t ⋏ dvd r.movingInputs.leftModulus (two*(r.movingInputs.twist+one)) ⋏
    le (cutoffWithSupply supplyThreshold r.movingInputs (movingOrder t)) cutoffCoordinate

private theorem lift_supply (T : PTm 2) (s g : Inputs) (t w : PTm 1)
    (hq : scalarAt s.leftModulus w = g.leftModulus) (hd : scalarAt s.twist w = g.twist)
    (hf : scalarAt (cutoffWithPlaces s t) w = cutoffWithPlaces g (scalarAt t w)) :
    scalarAt (cutoffWithSupply T s t) w = cutoffWithSupply T g (scalarAt t w) := by
  unfold scalarAt at hq hd hf ⊢
  simp only [cutoffWithSupply,cutoffWithPrincipal,nearExponent,towerBase,towerExponent,
    windowPower,blog,one,two,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,
    PTm.subst_zero,pw,subst_ap2,subst_inst2,subst_ap1,hq,hd,hf]

theorem supply_lift (r : Request) (t : PTm 1) :
    lift (RHContourQuery.lift (r.supplyFloor t)) =
      cutoffWithSupply supplyThreshold r.movingInputs (movingOrder t) := by
  have first : RHContourQuery.lift (r.supplyFloor t) =
      cutoffWithSupply supplyThreshold r.queryPairedSource (RHContourQuery.lift (two*t)) :=
    lift_supply _ r.pairedSource _ _ (fstT (var 0)) rfl rfl (r.query_floor_lift t)
  rw [first]
  exact lift_supply _ r.queryPairedSource _ _ (sndT (var 0)) rfl rfl
    (BlockNodesLift.lift_cutoff_with_places subst_pair_scale_floor r.queryPairedSource _)

private theorem at_point {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm 1) (k y : PTm n) :
    Γ ⊢[PRAAx] scalarAt (lift (RHContourQuery.lift a)) (pairT k (RHContourQuery.base y)) ≐
      scalarAt a y :=
  (agree_lift _ _ _).eqTrans (RHContourQuery.lifted a y zero zero)

private theorem supply_at {n : ℕ} {Γ : List (Fm PTm n)} (r : Request) (t : PTm 1) (k y : PTm n)
    (guard : Γ ⊢[PRAAx] (r.cofinalGuard t).subst (fun _ => pairT k (RHContourQuery.base y)))
    (div : Γ ⊢[PRAAx] dvd (scalarAt modulus y) (two*(scalarAt r.d y+one)))
    (large : Γ ⊢[PRAAx] le (scalarAt (r.supplyFloor t) y) k) :
    Γ ⊢[PRAAx] (r.supplyGuard t).subst (fun _ => pairT k (RHContourQuery.base y)) := by
  unfold supplyGuard
  refine .andI guard (.andI ?_ ?_)
  · simp only [subst_dvd,PTm.subst_mul,PTm.subst_add,two,one,PTm.subst_succ,PTm.subst_zero]
    have hq := at_point (Γ := Γ) modulus k y
    have hd := at_point (Γ := Γ) r.d k y
    change Γ ⊢[PRAAx] dvd (scalarAt (lift (RHContourQuery.lift modulus)) _)
      (two*(scalarAt (lift (RHContourQuery.lift r.d)) _+one))
    ipra_rw [hq,hd]
    exact div
  · rw [← r.supply_lift t]
    simpa only [subst_le,scalarAt] using le_congr (at_point (r.supplyFloor t) k y).eqSymm
      (cutoff_coordinate_at k (RHContourQuery.base y)).eqSymm large

theorem supply_interval {Γ : List (Fm PTm 1)} (r : Request) (t j L : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (floor : Γ ⊢[PRAAx] le (r.supplyFloor t) (unit j)) :
    Γ ⊢[PRAAx] interval (r.supplyGuard t) j L x := by
  have hT : Γ ⊢[PRAAx] le one r.frame.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid _ hN))
  have div : Γ ⊢[PRAAx] dvd (scalarAt modulus (var 0)) (two*(scalarAt r.d (var 0)+one)) := by
    rw [scalarAt_var,scalarAt_var]
    exact (OrdinaryInvolutionSelection.guards r.frame hT).andE₂.andE₂
  have room : Γ ⊢[PRAAx] le (scalarAt (r.supplyFloor t) (var 0)) (unit j) := by
    rwa [scalarAt_var]
  have guards := r.interval_guards t j L hN
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) floor))
  ipra_enter [lo,hi] with [div,room] using [subst_dvd,subst_scalarAt,subst_unit]
  have here := (guards.allOpen.wk.wk.impE lo).impE hi
  simp only [Syn.shift,Request.x,RHContourQuery.base,RHContourQuery.atPoint,subst_pairT,Syn.subst_var,
    PTm.subst_zero] at here ⊢
  exact r.supply_at t (var 0) (var 1) here div (le_trans room lo)

#print axioms supply_lift
#print axioms supply_interval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
