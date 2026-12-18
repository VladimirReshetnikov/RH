import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadicFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicEvaluation

/-! # Summing signed valuations of algebraic slots after clearing

The entries of b are the valuations multiplied by the common clearing
factor. Neither the individual algebraic factors nor their valuations
before scaling have to be rational codes. The common multiplier is
rational and its contribution is computed exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedIncidence (constant_sum)
open FactorVector (subst_val)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalGainPrice (at_shift)
open Primes (prime)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuation (value nonzero)
open RationalProductValues (pairedOrder subst_pairedOrder paired_positive regular values_at value_product)
open RationalScalarDeterminantGaussianEmbedding (subst_product)
open Valuation (val)
open private fixed_at from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantRatios

variable {n : ℕ} {Γ : List (Fm PTm n)} {Δ : List (Fm PTm 2)}
  {q p c H m : PTm 1} {a : ZT n} {b : ZB}

theorem ChainRatios.fixed_value (d : ChainRatios) (m : PTm 1)
    (hl : Δ ⊢[PRAAx] prime (var 0)) (hh : Δ ⊢[PRAAx] le one (Syn.shift H)) :
    Δ ⊢[PRAAx] nonzero (Syn.shift ((d.fixed H).base m)) ⋏
      ZT.eq (value (var 0) (Syn.shift ((d.fixed H).base m)))
        (ZT.ofNat (Syn.shift m * val (var 0) (Syn.shift H))) := by
  let F := (d.fixed H).h
  have reg : Δ ⊢[PRAAx] regular F (Syn.shift m) (Syn.shift H) := by
    unfold regular
    ipra_enter [_hi] with [hl,hh] using [subst_prime]
    rw [show F = natCode (var 1) from rfl,fixed_at]
    exact (value_natCode _ _ hl hh).andE₁
  have v := value_product hl reg
  unfold base
  simp only [Syn.shift,subst_product]
  refine .andI v.andE₁ (ZT.derive ((ZT.toZ_eq v.andE₂).trans ?_))
  unfold RationalProductValues.total
  refine (constant_sum (K := ZT.ofNat (val (var 0) (Syn.shift H))) ?_).trans ?_
  · ipra_enter [_hi] with [hl,hh] using [subst_prime,subst_val,ZT.subst_ofNat]
    apply ZT.derive
    rw [ZT.toZ_eq (values_at _ _ _ _),show F = natCode (var 1) from rfl,fixed_at]
    exact ZT.toZ_eq (value_natCode _ _ hl hh).andE₂
  · simp only [Syn.shift,ZT.toZ_ofNat,Q.mk_mul,map_mul]

namespace Evaluation

variable (e : Evaluation) (U k : PTm 2)

def slots (b : ZB) (q p m c : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶ e.observed U k (var 1)
    (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift c))
    (var 0) (var 2) (b.val (var 0) (pairT (var 1) (var 2))))

theorem slots_sum (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p))
    (h : Δ ⊢[PRAAx] e.slots U k b q p m c) :
    Δ ⊢[PRAAx] zle (b.sum (Syn.shift m) (pairT (var 0) (var 1)))
      (ZT.ofNat (Syn.shift m)*(allowanceRow c (pairedOrder q p (num 4))).val (var 0) (var 1)) := by
  let x : PTm 2 := pairT (var 0) (var 1)
  suffices all : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      zle (ZT.ofNat (Syn.shift one)*b.val (var 0) (Syn.shift x)+
        ZT.ofNat (Syn.shift zero)*b.val (var 0) (Syn.shift x))
        (((allowanceRow c (pairedOrder q p (num 4))).val (var 0) (var 1)).subst (fun i => var i.succ))) by
    have s := SignedUniform.paired b b one zero (Syn.shift m) x x _ all
    ipra_zle zsl s
  ipra_enter [hi] with [hl,hq,hp] using [subst_prime,ZB.subst_val]
  have data := h.allOpen.wk.impE hi
  have cap := e.read_bound hl hq hp (e.reads_of_observed U k hl hq hp data)
  ipra_scope i sh Ξ
  have a := allowance_at (Γ := Ξ) (var 1 : PTm 3) (var 2) (c := c)
    (H := pairedOrder q p (num 4)) (a := b.val (var 0) (pairT (var 1) (var 2))) (by
      simpa only [Ξ,scalarAt,subst_pairedOrder,PTm.subst_num,Syn.shift,Syn.subst_subst,Syn.subst_var,
        show (fun i : Fin 1 => var i.succ.succ : Fin 1 → PTm 3) = (fun _ => var 2) by
          funext i; fin_cases i; rfl] using cap)
  simp only [x,subst_pairT,Syn.subst_var]
  change Ξ ⊢[PRAAx] zle (ZT.ofNat one*b.val (var 0) (pairT (var 1) (var 2))+
    ZT.ofNat zero*b.val (var 0) (pairT (var 1) (var 2))) _
  ipra_zle zsl a

theorem slot_cost (d : ChainRatios) (K J : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p))
    (h : Δ ⊢[PRAAx] e.slots U k b q p m c) :
    let W := d.fixed (pairedOrder q p (num 4))
    let A := dyadicFamily K J c
    Δ ⊢[PRAAx] nonzero (Syn.shift (W.base m)) ⋏
      zle (b.sum (Syn.shift m) (pairT (var 0) (var 1)))
        ((A.feeSum m).val (var 0) (var 1) + ZT.ofNat (Syn.shift c)*value (var 0) (Syn.shift (W.base m))) := by
  intro W A
  let H := pairedOrder q p (num 4)
  have pos : Δ ⊢[PRAAx] le one (Syn.shift H) := by
    simp only [H,Syn.shift,subst_pairedOrder,PTm.subst_num]
    exact paired_positive (num 4) hq hp
  have u := d.fixed_value m hl pos
  have v := e.slots_sum U k hl hq hp h
  have r := combine_at (Δ := Δ) (dyadicRow c) (valuationRow H) c (var 0) (var 1)
  rw [dyadic_at,valuation_at,at_shift,at_shift] at r
  have f := dyadic_fees (Ξ := Δ) K J c m
  refine .andI u.andE₁ ?_
  unfold allowanceRow at v
  ipra_zle zsl v with ZT.toZ_eq f + 𝔞 (Syn.shift c)*ZT.toZ_eq u.andE₂ -
    𝔞 (Syn.shift m)*ZT.toZ_eq r

end Evaluation

#print axioms ChainRatios.fixed_value
#print axioms Evaluation.slots_sum
#print axioms Evaluation.slot_cost

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
