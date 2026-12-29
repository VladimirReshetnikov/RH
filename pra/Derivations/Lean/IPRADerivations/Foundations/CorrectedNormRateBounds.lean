import IPRADerivations.Foundations.CubicScaleReservesAndFeeReductions

/-! # Corrected norm rate bounds, power distribution, and padded height splits

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. Nonnegativity of `targetAt` and `targetCharge` at nonnegative prices
   (`TerminalCorrectedGramUnitBounds`).
2. Positivity of `GramRates` denominators (`TerminalGeneratorSharedGrid.gram_positive`,
   `TerminalLatticeSample.denominator_positive`).
3. Power distribution across a triple product (`TerminalCorrectedSamples.distribute`).
4. Weakening a cleared archimedean norm bound and splitting `HeightBudget.padded.arch`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.CorrectedNormRateBounds

open_ipra
open LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (HeightBudget refinement rawTarget raisedTarget targetAt targetCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At any nonnegative price `a`, the scaled and raised rate target `targetAt u a` is nonnegative. -/
theorem targetAt_nonneg (u : PTm n) (a : ZT n) (ha : Γ ⊢[PRAAx] zle (ZT.ofNat zero) a) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (targetAt u a) := by
  ipra_zle [targetAt, raisedTarget, rawTarget] 𝔞 (refinement u) * zsl ha + sl (zero_le two)

/-- At any nonnegative price `a`, the charged target `targetCharge u a` is nonnegative. -/
theorem targetCharge_nonneg (u : PTm n) (a : ZT n) (ha : Γ ⊢[PRAAx] zle (ZT.ofNat zero) a) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (targetCharge u a) := by
  have h := targetAt_nonneg u a ha
  ipra_zle [targetCharge] zsl h + sl (zero_le one)

/-- Positivity of both the inner Gram denominator and the full four-factor rate denominator. -/
theorem gramRate_denom_pos (D_sel D_sh D_gam D_vol k r : PTm n)
    (h1 : Γ ⊢[PRAAx] le one D_sel) (h2 : Γ ⊢[PRAAx] le one D_sh)
    (h3 : Γ ⊢[PRAAx] le one D_gam) (h4 : Γ ⊢[PRAAx] le one D_vol) :
    Γ ⊢[PRAAx] le one (D_sel * pw D_sh (monus k r)) ⋏
      le one (D_sel * pw D_sh (monus k r) * pw D_gam (monus k r) * D_vol) := by
  have hgram : Γ ⊢[PRAAx] le one (D_sel * pw D_sh (monus k r)) :=
    Common.one_le_mul _ _ h1 (pw_one_le h2 (monus k r))
  exact .andI hgram (Common.one_le_mul _ _ (Common.one_le_mul _ _ hgram (pw_one_le h3 (monus k r))) h4)

/-- Distribute an outer exponent `m` over `D * G^u * Z`, commuting the exponents on `G`. -/
theorem pw_triple_distribute (D G Z u m : PTm n) :
    Γ ⊢[PRAAx] pw (D * pw G u * Z) m ≐ pw D m * pw (pw G m) u * pw Z m := by
  have comm : Γ ⊢[PRAAx] pw (pw G u) m ≐ pw (pw G m) u :=
    (pw_pow G u m).eqTrans ((congrAp2 powF (mul_comm u m) (.eqRefl G)).eqTrans (pw_pow G m u).eqSymm)
  exact (pw_mul_bases _ _ _).eqTrans
    (congrMul ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) comm)) (.eqRefl _))

/-- Weaken a cleared rational bound `V * N ≤ U * D` along `U * V' ≤ U' * V` when `1 ≤ V`. -/
theorem signedArchimedean_weaken_bound (V U V' U' N D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V)
    (hfrac : Γ ⊢[PRAAx] le (U * V') (U' * V))
    (h : Γ ⊢[PRAAx] le (V * N) (U * D)) :
    Γ ⊢[PRAAx] le (V' * N) (U' * D) := by
  have h1 : Γ ⊢[PRAAx] le (V * (V' * N)) (U * V' * D) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left V' h)
  have h2 : Γ ⊢[PRAAx] le (U * V' * D) (V * (U' * D)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right D hfrac)
  have hmul : Γ ⊢[PRAAx] le (V * (V' * N)) (V * (U' * D)) := le_trans h1 h2
  exact (lt_or_le (U' * D) (V' * N)).orE
    (le_lt_absurd _ hmul.wk (Order.mul_lt_mul_left hV.wk Prf.hyp0)) Prf.hyp0

/-- Padding the covolume by `1` increases `arch u` by exactly `1`. -/
theorem padded_arch_eq_add_one (b : HeightBudget n) (u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (b.padded.arch u) (b.arch u + ZT.ofNat one) := by
  apply ZT.derive
  simp only [HeightBudget.padded, HeightBudget.arch, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ring

/-- Splitting the padded archimedean plus finite charges against `b.total u + 1`. -/
theorem padded_arch_split (b : HeightBudget n) (u : PTm n) (h : Γ ⊢[PRAAx] b.fits) :
    Γ ⊢[PRAAx] zle (b.padded.arch u + b.finite u) (b.total u + ZT.ofNat one) := by
  have hs := b.split u h
  ipra_zle [HeightBudget.padded, HeightBudget.arch] zsl hs

#print axioms targetAt_nonneg
#print axioms targetCharge_nonneg
#print axioms gramRate_denom_pos
#print axioms pw_triple_distribute
#print axioms signedArchimedean_weaken_bound
#print axioms padded_arch_eq_add_one
#print axioms padded_arch_split

end LeanProofs.IPRA.Foundations.CorrectedNormRateBounds
