import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFourFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlaneTests
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePowerReadings

/-! # Integer valuations for each entry of the repeated plane

The inverse ratio at the test indexed by i contributes
vₚ(Q) + 2vₚ(T) + c(vₚ(Dᵢ) − vₚ(Cᵢ)). The remaining slots each
contribute vₚ(T). These formulas involve no matrix operations. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open FactorVector (subst_val)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Primes (prime)
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuation (value nonzero value_power congr_value)
open RationalPrimeValuationOrder (value_reciprocal)
open RationalValueClearing (fraction_value)
open Valuation (val)
open ValuationMul (val_one val_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p y : PTm n} {Q T : PTm 1}

def entryCharge (p Q T c C D : PTm n) :=
  ZT.ofNat (val p Q + two*val p T) + ZT.ofNat c*(ZT.ofNat (val p D)-ZT.ofNat (val p C))

def chargeBody (Q T c : PTm 1) (C D : PTm 2) : ZB :=
  let x := sndT (var 1 : PTm 2)
  let z := entryCharge (fstT (var 1)) (repeatTerm Q) (repeatTerm T) (repeatTerm c)
    (inst2 (succ C) (var 0) x) (inst2 (succ D) (var 0) x)
  ⟨z.pos,z.neg⟩

def referenceBody (T : PTm 1) := ZB.ofNat (val (fstT (var 1)) (repeatTerm T))

theorem charge_read (Q T c : PTm 1) (C D : PTm 2) (i p y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((chargeBody Q T c C D).val i (pairT p y))
      (entryCharge p (scalarAt Q y) (scalarAt T y) (scalarAt c y)
        (inst2 (succ C) i y) (inst2 (succ D) i y)) := by
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![i,pairT p y]
    (entryCharge (fstT (var 1)) (repeatTerm Q) (repeatTerm T) (repeatTerm c)
      (inst2 (succ C) (var 0) (sndT (var 1))) (inst2 (succ D) (var 0) (sndT (var 1))))) _
  simp only [entryCharge,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add,ZT.subst_sub,subst_val,
    PTm.subst_mul,PTm.subst_add,two,one,PTm.subst_succ,PTm.subst_zero,subst_inst2,repeatTerm,
    subst_scalarAt,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add,ZT.subst_sub,
    subst_val,subst_scalarAt,subst_inst2]
  exact ZT.derive rfl

theorem reference_read (T : PTm 1) (i p y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((referenceBody T).val i (pairT p y)) (ZT.ofNat (val p (scalarAt T y))) := by
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![i,pairT p y]
    (ZT.ofNat (val (fstT (var 1)) (repeatTerm T)))) _
  simp only [ZT.subst_ofNat,subst_val,repeatTerm,subst_scalarAt,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [ZT.subst_ofNat,subst_val,subst_scalarAt]
  exact ZT.derive rfl

theorem power_value (i : PTm n) (c : PTm 1) (C D : PTm 2) (hp : Γ ⊢[PRAAx] prime p)
    (y : PTm n) :
    let x := inst2 (powerReadings (succ C) (succ D) c) i (pairT p y)
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (ZT.ofNat (scalarAt c y)*
      (ZT.ofNat (val p (inst2 (succ C) i y))-ZT.ofNat (val p (inst2 (succ D) i y)))) := by
  have pos (A : PTm 2) : Γ ⊢[PRAAx] le one (inst2 (succ A) i y) := by
    rw [inst2,PTm.subst_succ]
    exact Common.one_le_succ _
  have v := fraction_value hp (pos C) (pos D)
  have w := value_power p _ (scalarAt c y) hp v.andE₁
  have h := congr_value p _ _ hp w.andE₁ (rationalEq_of_eq (power_reading (succ C) (succ D) c i p y))
  refine .andI h.andE₁ ?_
  ipra_lc ZT.toZ_eq h.andE₂ + ZT.toZ_eq w.andE₂ + 𝔞 (scalarAt c y)*ZT.toZ_eq v.andE₂

theorem charge_entry (i : PTm n) (c : PTm 1) (C D : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (scalarAt Q y))
    (ht : Γ ⊢[PRAAx] le one (scalarAt T y)) :
    let r := (repeatedPlane Q T).ratio one (powerReadings (succ C) (succ D) c)
    Γ ⊢[PRAAx] ZT.eq ((finiteValues r).finiteBody.val i (pairT p y))
      ((chargeBody Q T c C D).val i (pairT p y)) := by
  intro r
  have q := repeat_read (Γ := Γ) Q i p y
  have t := repeat_read (Γ := Γ) T i p y
  have v := value_natCode _ _ hp (le_congr (.eqRefl _) t.eqSymm ht)
  have x := power_value i c C D hp y
  have z := plane_ratio hp (le_congr (.eqRefl _) q.eqSymm hq) v.andE₁ (le_refl one) x.andE₁
  apply ZT.derive
  rw [Family.finiteBody,ZT.toZ_eq (finiteValues_at r i p y),ZT.toZ_eq (charge_read Q T c C D i p y)]
  dsimp only [r,repeatedPlane]
  rw [ratio_at,plane_at]
  have oneAt : inst2 one i (pairT p y) = one := by simp [inst2]
  have ref : inst2 (natCode (repeatTerm T)) i (pairT p y) =
      natCode (inst2 (repeatTerm T) i (pairT p y)) := by simp only [inst2,subst_natCode]
  rw [oneAt,ref]
  rw [ZT.toZ_eq z.andE₂]
  unfold entryCharge
  simp only [ZT.toZ_sub,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq x.andE₂,ZT.toZ_eq v.andE₂,
    ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_add,LeanProofs.IPRA.Q.mk_mul,map_add,map_mul,natEq (val_one hp.andE₁),LeanProofs.IPRA.Q.mk_zero,map_zero,
    natEq (val_congr p t),natEq (val_congr p q)]
  ring

theorem reference_entry (i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one (scalarAt T y)) :
    let w := reciprocal (natCode (repeatTerm T))
    Γ ⊢[PRAAx] ZT.eq ((finiteValues w).finiteBody.val i (pairT p y))
      ((referenceBody T).val i (pairT p y)) := by
  intro w
  have t := repeat_read (Γ := Γ) T i p y
  have v := value_natCode _ _ hp (le_congr (.eqRefl _) t.eqSymm ht)
  have z := value_reciprocal _ _ hp v.andE₁
  apply ZT.derive
  rw [Family.finiteBody,ZT.toZ_eq (finiteValues_at w i p y),ZT.toZ_eq (reference_read T i p y)]
  dsimp only [w]
  have ref : inst2 (reciprocal (natCode (repeatTerm T))) i (pairT p y) =
      reciprocal (natCode (inst2 (repeatTerm T) i (pairT p y))) := by
    simp only [inst2,subst_reciprocal,subst_natCode]
  rw [ref,ZT.toZ_neg,ZT.toZ_eq z.andE₂,ZT.toZ_neg,ZT.toZ_eq v.andE₂]
  simp only [ZT.toZ_ofNat,natEq (val_congr p t),neg_neg]

#print axioms charge_entry
#print axioms reference_entry

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
