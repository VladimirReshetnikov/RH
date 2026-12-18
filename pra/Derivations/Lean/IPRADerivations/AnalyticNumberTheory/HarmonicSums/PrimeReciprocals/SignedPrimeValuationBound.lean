import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadic
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeExactDivisor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjection
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalNaturalLogarithm

/-! # Local valuation bounds with dyadic errors

A denominator of at most J binary digits costs J units. The remaining
allowance at p is c/2^p before rounding. The two costs add and the
same bound works for any number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (le_zfloor zfloor_le_of_lt_succ)
open GammaEulerMesh (factorial_positive)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainPrice (at_shift)
open GRH.TerminalGainWeight (column)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalLogarithmRate (under under_dyadic change_scale)
open RationalPrimeValuation (value)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowanceAt (p c H : PTm n) (a : ZT n) :=
  zle (ZT.ofNat (pw two p)*(a-ZT.ofNat (c*val p H))) (ZT.ofNat c)

def allowanceRow (c H : PTm 1) := combine (dyadicRow c) (valuationRow H) c

theorem allowance_at (p x : PTm n) {c H : PTm 1} {a : ZT n}
    (h : Γ ⊢[PRAAx] allowanceAt p (scalarAt c x) (scalarAt H x) a) :
    Γ ⊢[PRAAx] zle a ((allowanceRow c H).val p x) := by
  let D := pw two p
  let C := scalarAt c x
  have hd : Γ ⊢[PRAAx] le one D := pw_one_le Common.one_le_two _
  have low := le_zfloor _ _ D hd h
  have up := zfloor_le_of_lt_succ (ZT.ofNat C) (ZT.ofNat (quo C D)) D hd
    (by ipra_zle sl (Division.lt_mul_succ_quo (x := C) (Common.pos_of_one_le hd)))
  refine zle_congr rfl (ZT.toZ_eq (combine_at _ _ _ _ _)).symm ?_
  rw [dyadic_at,valuation_at]
  ipra_zle zsl low + zsl up

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L H J X m : PTm 1}

theorem allowance_price (hw : s.w = column M L) (hf : s.F = fact L)
    (hu : Δ ⊢[PRAAx] le one s.U) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M*s.N) L)
    (hh : Δ ⊢[PRAAx] le one H) (cap : Δ ⊢[PRAAx] le H (pw two J))
    (room : Δ ⊢[PRAAx] le (J+two) X) :
    Δ ⊢[PRAAx] bound s (ZT.ofNat zero) (allowanceRow s.c H) (ZT.ofNat (X*(s.U*s.F))) := by
  have scalar : Δ ⊢[PRAAx] under H one (s.U*fact L) (ZT.ofNat (one*(J*(s.U*s.F)))) := by
    refine change_scale (le_refl one) (Common.one_le_mul _ _ hu (factorial_positive L))
      (under_dyadic hh cap (zle_refl _)) ?_
    apply ZT.derive
    rw [hf]
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,Q.mk_one,map_one]
    ring
  have d := valuation_price_exact (s := {s with c := one}) hw hu hm hl scalar
  have z := dyadic_price (Δ := Δ) hw hf
  have eq := total_combine (Γ := Δ) s (dyadicRow s.c) (valuationRow H) s.c
  unfold bound at d z ⊢
  change Δ ⊢[PRAAx] zle (ZT.ofNat (s.U*s.F*one)*ZT.ofNat zero+
    ZT.ofNat (s.K*s.U)*total s (valuationRow H)) (ZT.ofNat (s.K*one)*ZT.ofNat (J*(s.U*s.F))) at d
  unfold allowanceRow
  ipra_zle 𝔞 s.c*zsl d + zsl z + 𝔞 (s.K*s.c*s.U*s.F)*sl room with -𝔞 (s.K*s.U)*ZT.toZ_eq eq

def localAllowance (t : PTm 2) (m N c H : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶ prime (var 0) ⟶
      allowanceAt (var 0) (scalarAt c (var 2)) (scalarAt H (var 2))
        (-value (var 0) (inst2 t (var 1) (pairT (var 0) (var 2))))))

theorem local_height {t : PTm 2} (hw : s.w = column M L) (hf : s.F = fact L)
    (hu : Δ ⊢[PRAAx] le one s.U) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M*s.N) L)
    (hh : Δ ⊢[PRAAx] le one H) (cap : Δ ⊢[PRAAx] le H (pw two J))
    (room : Δ ⊢[PRAAx] le (J+two) X)
    (h : Δ ⊢[PRAAx] localAllowance t m s.N s.c H) :
    Δ ⊢[PRAAx] (finiteValues t).each s m (ZT.ofNat (X*(s.U*s.F))) := by
  apply Family.each_of_bound _ hw (allowance_price hw hf hu hm hl hh cap room)
  unfold Family.dominated Family.below
  ipra_enter [hi]
  refine .andI ?_ ?_
  · have zero_at : (finiteValues t).arch.val (var 0 : PTm 2) (var 1) = ZT.ofNat zero := by
      change (⟨inst2 zero _ _,inst2 zero _ _⟩ : ZT 2) = _
      simp [inst2,ZT.ofNat]
    rw [zero_at]
    exact zle_refl _
  have r := h.allOpen.wk.impE hi
  refine .allI (.impI (.impI ?_))
  refine zle_congr (ZT.toZ_eq (finiteValues_at t (var 1) (var 0) (var 2))).symm rfl ?_
  exact allowance_at _ _ ((r.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

#print axioms allowance_at
#print axioms allowance_price
#print axioms local_height

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
