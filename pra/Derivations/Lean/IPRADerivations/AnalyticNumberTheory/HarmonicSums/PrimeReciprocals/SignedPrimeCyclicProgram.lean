import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicWitness
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedSlotReadings
import IPRADerivations.Core.SumTactics

/-! # Canonical observations for cleared slots

Use the relative degree as the normalization index and the scaled
valuation of the actual factor as the signed entry. Rounding down
can only decrease the reading, even for negative valuations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor_bounds)
open Primes (prime)
open RationalCyclicAction (copies subst_copies)
open RationalPrimeValuation (value subst_value)
open RationalProductValues (slotReadings reading_at)
open LeanProofs.IPRA.SumTactics (inst2_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p j z : PTm n}

def parameter (a : PTm 2) : PTm 2 := inst2 a (fstT (var 1)) (sndT (var 1))

def action (U d D P : PTm 2) := copies U (parameter d*parameter D) (parameter P)

def entry (f x P : PTm 2) : ZB :=
  let r := value (fstT (var 1)) (inst2 f (var 0) (parameter x))
  let v := ZT.ofNat (parameter P)*r
  ⟨v.pos,v.neg⟩

def evaluation (f x d P : PTm 2) : Evaluation :=
  ⟨parameter d,one,entry f x P,⟨zero,zero⟩⟩

theorem parameter_at (a : PTm 2) (j ℓ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (parameter a) j (pairT ℓ z) ≐ inst2 a ℓ z := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT ℓ z] (parameter a) ≐ _
  simp only [parameter,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  exact congrInst2 a (fst_pair _ _) (snd_pair _ _)

theorem action_at (U d D P : PTm 2) (j ℓ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (action U d D P) j (pairT ℓ z) ≐
      copies (inst2 U j (pairT ℓ z)) (inst2 d ℓ z*inst2 D ℓ z) (inst2 P ℓ z) := by
  ipra_congr (copies (var 0) (var 1*var 2) (var 3) : PTm 4)
    with [.eqRefl (inst2 U j (pairT ℓ z)),parameter_at d j ℓ z,parameter_at D j ℓ z,
      parameter_at P j ℓ z] using [inst2,action,subst_copies]

theorem entry_at (f x P : PTm 2) (j ℓ z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((entry f x P).val j (pairT ℓ z))
      (ZT.ofNat (inst2 P ℓ z)*value ℓ (inst2 f j (inst2 x ℓ z))) := by
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![j,pairT ℓ z] (ZT.ofNat (parameter P)*
    value (fstT (var 1)) (inst2 f (var 0) (parameter x)))) _
  simp only [ZT.subst_ofNat,ZT.subst_mul,subst_value,subst_inst2,parameter,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [ZT.subst_ofNat,ZT.subst_mul,subst_value,subst_inst2]
  exact ZT.derive rfl

private theorem zero_val (j z : PTm n) :
    (⟨zero,zero⟩ : ZB).val j z = ZT.ofNat zero := by
  simp only [ZB.val,SumTactics.inst2_zero,ZT.ofNat]

theorem observed (f x d D P U e : PTm 2) {i : PTm n} (hl : Γ ⊢[PRAAx] prime ℓ)
    (hd : Γ ⊢[PRAAx] le one (inst2 d ℓ z))
    (h : Γ ⊢[PRAAx] cyclicTest ℓ q p (inst2 d ℓ z*inst2 D ℓ z) (inst2 U j (pairT ℓ z))
      (inst2 f j (inst2 x ℓ z)) i (inst2 e j (pairT ℓ z))) :
    Γ ⊢[PRAAx] (evaluation f x d P).observed (action U d D P) e ℓ q p
      (inst2 D ℓ z*inst2 P ℓ z) j z ((slotReadings f d P x).val j (pairT ℓ z)) := by
  let a := (entry f x P).val j (pairT ℓ z)
  let v := ZT.ofNat (inst2 P ℓ z)*value ℓ (inst2 f j (inst2 x ℓ z))
  have r := parameter_at (Γ := Γ) d j ℓ z
  have eq : Γ ⊢[PRAAx] ZT.eq a v := entry_at _ _ _ _ _ _
  have bound : Γ ⊢[PRAAx] zle (a-ZT.ofNat zero) v := by ipra_zle 0 with -ZT.toZ_eq eq
  have size := (congrMul r (.eqRefl (inst2 D ℓ z*inst2 P ℓ z))).eqTrans (mul_assoc _ _ _).eqSymm
  have done := evidence_of_copies hl h bound size (action_at U d D P j ℓ z)
  simp only [evaluation,Evaluation.observed,inst2_one,zero_val]
  refine .andI (le_refl _) (.andI (le_congr (.eqRefl _) r.eqSymm hd) (.andI ?_ done))
  change Γ ⊢[PRAAx] zle (ZT.ofNat (inst2 (parameter d) j (pairT ℓ z)*one)*
    (slotReadings f d P x).val j (pairT ℓ z)) (a-ZT.ofNat zero)
  have read := reading_at (Γ := Γ) f d P x j ℓ z
  have floor := (zfloor_bounds v _ hd).andE₁
  ipra_rw [r] using [ZT.subst_ofNat,ZT.subst_mul]
  change Γ ⊢[PRAAx] zle (ZT.ofNat (inst2 d ℓ z*one)*
    (slotReadings f d P x).val j (pairT ℓ z)) (a-ZT.ofNat zero)
  ipra_zle [v,one] zsl floor with ZT.toZ_eq eq - 𝔞 (inst2 d ℓ z)*ZT.toZ_eq read

#print axioms action_at
#print axioms entry_at
#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram
