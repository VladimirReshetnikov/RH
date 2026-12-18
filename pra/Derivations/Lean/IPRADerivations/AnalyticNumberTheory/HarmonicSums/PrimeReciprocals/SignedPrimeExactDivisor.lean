import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDivisor

/-! # Lossless comparison of the finite valuation price with log D

The reciprocal of the prime product below the horizon has a negative
logarithm bound. Its magnitude is at least the weighted valuation sum
on the harmonic mesh. The product divides D even if D lies far beyond
the prime cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open FactorVector (R fB f_zero inst2_fB R_pos inv_all)
open GammaEulerMesh (factorial_positive)
open GRH.PrimeRemainderHarmonicBound (logNum)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column column_reads log reads)
open Products (fact)
open RationalLogarithmRate (under under_reciprocal_harmonic under_one under_congr
  power under_product_sum under_compare change_scale)
open Valuation (val isP isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor (i M L e : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*succ i) L) :
    Γ ⊢[PRAAx] under one (pw i (isP i*e)) (fact L)
      (-(ZT.ofNat (log M L i)*ZT.ofNat e)) := by
  ipra_cases isP_01 i as [off,on] with [hm,hl]
  · refine under_congr (factorial_positive L) (.eqRefl one) (f_zero off).eqSymm
      (.eqRefl _) ?_ (under_one _ (factorial_positive L))
    apply ZT.derive
    have hz : (isP i ≐ zero) :: Γ ⊢[PRAAx] log M L i ≐ zero := mul_eq_zero_of_left off
    simp only [ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat,
      natEq hz,Q.mk_zero,map_zero]
    ring
  · have rate := under_reciprocal_harmonic (le_trans Common.one_le_two (prime_of_isP on).andE₁) hm hl
    refine under_congr (factorial_positive L) (pw_base_one _) (.eqRefl _) (.eqRefl _) ?_
      (power (isP i*e) (factorial_positive L) rate)
    apply ZT.derive
    unfold log logNum
    simp only [ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring

private theorem reciprocal_row (D : PTm 1) (w : PTm 2) (i x M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*succ i) L)
    (h : Γ ⊢[PRAAx] inst2 w i x ≐ log M L i) :
    Γ ⊢[PRAAx] under one (pw i (isP i*val i (scalarAt D x))) (fact L)
      ((-weighted (valuationRow D) w).val i x) := by
  refine under_congr (factorial_positive L) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (factor i M L _ hm hl)
  apply ZT.derive
  change _ = ZT.toZ Γ (-((weighted (valuationRow D) w).val i x))
  simp only [ZT.toZ_neg,weighted_value,valuation_at,ZT.toZ_mul,ZT.toZ_ofNat,natEq h]

theorem reciprocal_valuation (D : PTm 1) (w : PTm 2) (N x M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*N) L)
    (h : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] under one (R N (scalarAt D x)) (fact L)
      (-((weighted (valuationRow D) w).sum N x)) := by
  have hd := factorial_positive (Γ := Γ) L
  refine under_congr hd (prod_one N x) (.eqRefl _) (.eqRefl _) (ZT.derive ?_)
    (under_product_sum one fB (-weighted (valuationRow D) w) x (scalarAt D x) x N _ hd ?_)
  · rw [ZT.toZ_neg,ZB.toZ_sum_neg]
  · ipra_enter [hi] with [hm,hl] using [fact,subst_scalarAt]
    rw [inst2_fB]
    have identity : ∀ p y : PTm (n+1), inst2 one p y = one := by simp [inst2]
    rw [identity]
    exact reciprocal_row D w _ _ _ _ hm (le_trans (mul_le_mul_left _ hi) hl)
      (h.allOpen.wk.impE hi)

variable {Δ : List (Fm PTm 1)} {s : Scale} {D M L β : PTm 1}

theorem valuation_price_exact (hw : s.w = column M L)
    (hu : Δ ⊢[PRAAx] le one s.U) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M*s.N) L)
    (price : Δ ⊢[PRAAx] under D one (s.U*fact L) (ZT.ofNat (s.c*β))) :
    Δ ⊢[PRAAx] bound s (ZT.ofNat zero) (valuationRow D) (ZT.ofNat β) := by
  have logs := column_reads (Γ := Δ) M L s.N (var 0)
  rw [at_variable,at_variable,← hw] at logs
  have inv := reciprocal_valuation D s.w _ _ _ _ hm hl logs
  rw [at_variable] at inv
  have hd := Common.one_le_mul _ _ hu (factorial_positive L)
  have scaled : Δ ⊢[PRAAx] under one (R s.N D) (s.U*fact L)
      (ZT.ofNat s.U*(-total s (valuationRow D))) := by
    refine change_scale (factorial_positive L) hd inv ?_
    apply ZT.derive
    simp only [total,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring
  have pos := Common.pos_of_one_le price.andE₁.andE₁
  have div := dvd_le' (R_pos s.N D) (inv_all pos).andE₁ pos
  have cmp := under_compare hd price scaled
    (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm div)
  unfold bound
  ipra_zle 𝔞 s.K*zsl cmp

#print axioms reciprocal_valuation
#print axioms valuation_price_exact

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
