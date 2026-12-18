import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerDyadic
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeValuationBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionRatio
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

/-! # Simultaneous realization of every local allowance

One positive integer has valuation c v_p(H) + floor(c/2^p) at each
tested prime. Repeating its reciprocal in every slot gives the full
allowed contribution at all slots and primes at once. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalGainPrice (at_variable)
open PrimePowerDyadic (allowance allowance_value allowance_pos subst_allowance)
open Primes (prime)
open RationalDivision (reciprocal subst_reciprocal)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuation (value nonzero)
open RationalPrimeValuationOrder (value_reciprocal)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c H N : PTm n}

def repeatTerm (t : PTm 1) := scalarAt t (sndT (var 1 : PTm 2))

theorem repeat_read (t : PTm 1) (i p y : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeatTerm t) i (pairT p y) ≐ scalarAt t y := by
  simp only [inst2,repeatTerm,subst_scalarAt,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [snd_pair p y] using [subst_scalarAt]

theorem repeat_index (t : PTm 1) :
    let i := fstT (var 1 : PTm 2)
    let x := pairT (var 0) (sndT (var 1 : PTm 2))
    ∀ {Δ : List (Fm PTm 2)}, Δ ⊢[PRAAx] inst2 (repeatTerm t) i x ≐ Syn.shift (atIndex t) := by
  intro i x Δ
  simpa only [Syn.shift,atIndex,subst_scalarAt,subst_sndT,Syn.subst_var,show (0 : Fin 1).succ = 1 from rfl]
    using repeat_read (Γ := Δ) t i (var 0) (sndT (var 1))

theorem allowance_reciprocal (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) (hh : Γ ⊢[PRAAx] le one H) :
    let u := natCode (allowance N H c c)
    Γ ⊢[PRAAx] nonzero u ⋏ ZT.eq (-value p (reciprocal u))
      (ZT.ofNat (c*val p H + quo c (pw two p))) := by
  have a := value_natCode _ _ hp (allowance_pos N c c hh)
  have b := value_reciprocal _ _ hp a.andE₁
  have e := allowance_value c c hp hn hh
  refine .andI a.andE₁ ?_
  ipra_lc ZT.toZ_eq a.andE₂ - ZT.toZ_eq b.andE₂ + natEq e

theorem optimal_allowance (c : PTm n) {u : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) (hh : Γ ⊢[PRAAx] le one H)
    (eq : Γ ⊢[PRAAx] u ≐ allowance N H c c) :
    Γ ⊢[PRAAx] allowanceAt p c H (-value p (reciprocal (natCode u))) := by
  have e := (allowance_reciprocal c hp hn hh).andE₂
  have b := Division.mul_quo_le (Γ := Γ) (x := c)
    (Common.pos_of_one_le (pw_one_le Common.one_le_two p))
  suffices a : Γ ⊢[PRAAx] allowanceAt p c H
      (-value p (reciprocal (natCode (allowance N H c c)))) by
    ipra_rw [eq] using [subst_natCode,subst_reciprocal,RationalPrimeValuation.subst_value,
      ZT.subst_neg,allowanceAt,SignedBlocks.subst_zle,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_sub]
    exact a
  unfold allowanceAt
  ipra_zle sl b with -𝔞 (pw two p)*ZT.toZ_eq e

variable {Δ : List (Fm PTm 1)} {H : PTm 1}

theorem repeat_allowance (m N c : PTm 1) (hh : Δ ⊢[PRAAx] le one H) :
    Δ ⊢[PRAAx] localAllowance (reciprocal (natCode (repeatTerm (allowance N H c c)))) m N c H := by
  have high : Δ ⊢[PRAAx] le one (scalarAt H (var 0)) := by rw [at_variable]; exact hh
  have read : Syn.shift (Syn.shift N) = scalarAt N (var 2) := by
    have h := congrArg (fun a : PTm 1 => Syn.shift (Syn.shift a)) (at_variable N)
    simp only [Syn.shift,subst_scalarAt,Syn.subst_var] at h
    exact h.symm
  unfold localAllowance
  ipra_enter [_hj] with [high] using [subst_scalarAt]
  ipra_enter [hi,hp] with [high] using [subst_scalarAt]
  unfold Syn.shift at read
  rw [read] at hi hp high ⊢
  simp only [inst2,subst_reciprocal,subst_natCode]
  apply optimal_allowance _ hp hi high
  simpa only [inst2,scalarAt,subst_allowance] using
    repeat_read (Γ := _) (allowance N H c c) (var 1) (var 0) (var 2 : PTm 3)

#print axioms repeat_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
