import IPRADerivations.Algebra.DividedPowers.CurveThetaAddition
import IPRADerivations.Algebra.DividedPowers.WeightedThetaAddition
import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Foundations.GuardedTotalization

/-! # Sharpness of Last-Row Truncation in Four-Speed Euler Theta Identities

Embedded iPRA (`Γ ⊢[PRAAx] ...`) formalization of the last-row perturbation sharpness
theorem (`sections/rh_order.tex`, Change 7 `EulerThetaIdentity`, and `tests/euler_theta.py`
`test_addition` lines 35–37):

1. **`lastRowDelta` and `perturbLastRow`**:
   Constructs a length-`succ N` table/jet `lastRowDelta q F N Δ` vanishing at all rows `i < N`
   and equal to `Δ` at the final row `N`, and `perturbLastRow q F N V Δ = V + lastRowDelta q F N Δ`.
2. **Product with `lastRowDelta` in both divided-power (`tableMul`) and Cauchy (`jetMul`) rings**:
   - Below row `N` (`m < N`), `tableMul q F R S (succ N) U (lastRowDelta q F N Δ)` and
     `jetMul q F R S (succ N) U (lastRowDelta q F N Δ)` vanish (`coeffZero q F`).
   - At the final row `N`, both equal `coeffMul q F R S (entry U zero) Δ`.
3. **General Truncation Sharpness (`table_eq_perturbation_sharp`, `jet_eq_perturbation_sharp`)**:
   For any identity `L = U * V` at length `succ N` where `U(0)` is invertible in `(q, F, R, S)`,
   perturbing `V` at row `N` by any `Δ` with `coeffUnit * Δ ≠ 0` preserves equality on all strict
   prefix rows `m < N` while provably breaking equality at the final row `N`
   (`Γ ⊢[PRAAx] neg (entry (reduceTable c' L) N ≐ entry (reduceTable c' R_pert) N)`).
4. **Euler Theta Sharpness on Raw Divided-Power Tables and Weighted Ordinary Series**:
   Specializes to `curve_theta_addition` and `weighted_theta_addition`, proving both the general
   nonzero-`Δ` sharpness theorems and the unconditional `Δ = coeffUnit q F R S` (`den[-1] += 1`)
   sharpness theorems in `[MonicCoefficients] [CoordinateCoefficients]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases eq_of_eqb)
open LeanProofs.IPRA.Combinatorics.BellBounds (binom_zero')
open LeanProofs.IPRA.Combinatorics.BellTriangle (binom_self')

/-! ## Section 1: Last-Row Perturbation Primitives and Convolution Formulas -/

section LastRowPerturbation

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Parameter code `⟨⟨q, F⟩, ⟨N, Δ⟩⟩` for `lastRowDelta`. -/
def lastRowDeltaData (q F N Δ : PTm n) : PTm n :=
  pairT (pairT q F) (pairT N Δ)
omit [Coefficients] in
ipra_subst lastRowDeltaData

/-- `PTm 2` body returning `Δ` at row `N` and `coeffZero q F` elsewhere. -/
def lastRowDeltaBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  sel (eqb (var 0) (fstT b)) (sndT b) (coeffZero (fstT a) (sndT a))

/-- Length-`succ N` table/jet supported exclusively at the final row `N` with value `Δ`. -/
def lastRowDelta (q F N Δ : PTm n) : PTm n :=
  sequence lastRowDeltaBody (succ N) (lastRowDeltaData q F N Δ)
omit [Coefficients] in
ipra_subst lastRowDelta [subst_sequence, subst_lastRowDeltaData]

/-- Perturb row `N` of a length-`succ N` table/jet `V` by adding `Δ`. -/
def perturbLastRow (q F N V Δ : PTm n) : PTm n :=
  jetAdd q F (succ N) V (lastRowDelta q F N Δ)
omit [Coefficients] in
ipra_subst perturbLastRow [subst_jetAdd, subst_lastRowDelta]

private theorem lastRowDeltaBody_at (q F N Δ i : PTm n) :
    Γ ⊢[PRAAx] inst2 lastRowDeltaBody i (lastRowDeltaData q F N Δ) ≐
      sel (eqb i N) Δ (coeffZero q F) := by
  ipra_eval [lastRowDeltaBody, lastRowDeltaData, sel, eqb, subst_coeffZero]

theorem lastRowDelta_lt (q F N Δ i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (lastRowDelta q F N Δ) i ≐ coeffZero q F := by
  have hi_succ : Γ ⊢[PRAAx] lt i (succ N) := Common.lt_succ_of_le (le_of_lt hi)
  have heqb0 : Γ ⊢[PRAAx] eqb i N ≐ zero := by
    refine .orE (eqb_cases i N) Prf.hyp0 ?_
    exact .botE _ (lt_irrefl i _ (lt_congr (.eqRefl i) (eq_of_eqb Prf.hyp0).eqSymm hi.wk))
  exact (sequence_decode lastRowDeltaBody hi_succ).eqTrans
    ((lastRowDeltaBody_at q F N Δ i).eqTrans (sel_zero heqb0))

theorem lastRowDelta_self (q F N Δ : PTm n) :
    Γ ⊢[PRAAx] entry (lastRowDelta q F N Δ) N ≐ Δ := by
  have hN_succ : Γ ⊢[PRAAx] lt N (succ N) := Common.lt_succ_of_le (le_refl N)
  exact (sequence_decode lastRowDeltaBody hN_succ).eqTrans
    ((lastRowDeltaBody_at q F N Δ N).eqTrans (sel_one (eqb_of_eq (.eqRefl N))))

theorem table_mul_lastRowDelta_lt (q F R S N U Δ m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (tableMul q F R S (succ N) U (lastRowDelta q F N Δ)) m ≐ coeffZero q F := by
  let E := lastRowDelta q F N Δ
  have hm_succ : Γ ⊢[PRAAx] lt m (succ N) := Common.lt_succ_of_le (le_of_lt hm)
  refine (entry_congr (table_mul_comm q F R S (succ N) U E hq hF) (.eqRefl m)).eqTrans ?_
  refine (table_mul_at q F R S (succ N) E U m hm_succ).eqTrans ?_
  refine fold_zero (binomialCross jetEntry jetEntry) q F (succ m) _ ?_
  dsimp only [E]
  ipra_enter [hi] with [hm] using [subst_crossData, subst_lastRowDelta, subst_coeffZero]
  ipra_scope i sh Δ_ctx shifting [q, F, R, S, N, U, Δ, m]
  have hiN : Δ_ctx ⊢[PRAAx] lt i N' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have hEi : Δ_ctx ⊢[PRAAx] inst2 jetEntry i (lastRowDelta q' F' N' Δ') ≐ coeffZero q' F' :=
    (jet_entry _ i).eqTrans (lastRowDelta_lt q' F' N' Δ' i hiN)
  exact (binomial_cross_at jetEntry jetEntry q' F' R' S' _ U' m' i).eqTrans
    ((scalar_right_congr q' F' _ ((mul_pair_congr q' F' R' S' hEi (.eqRefl _)).eqTrans
      (empty_left_product q' F' R' S' _))).eqTrans (scalar_zero_vec q' F' _))

theorem table_mul_lastRowDelta_self (q F R S N U Δ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] entry (tableMul q F R S (succ N) U (lastRowDelta q F N Δ)) N ≐
      coeffMul q F R S (entry U zero) Δ := by
  let E := lastRowDelta q F N Δ
  have hN_succ : Γ ⊢[PRAAx] lt N (succ N) := Common.lt_succ_of_le (le_refl N)
  refine (entry_congr (table_mul_comm q F R S (succ N) U E hq hF) (.eqRefl N)).eqTrans ?_
  refine (table_mul_at q F R S (succ N) E U N hN_succ).eqTrans ?_
  unfold binomialConvolution
  refine (coeff_sum_succ (binomialCross jetEntry jetEntry) q F N _).eqTrans ?_
  have hlow : Γ ⊢[PRAAx] coeffSum (binomialCross jetEntry jetEntry) q F N
      (crossData q F R S E U N) ≐ coeffZero q F := by
    refine fold_zero (binomialCross jetEntry jetEntry) q F N _ ?_
    dsimp only [E]
    ipra_enter [hi] using [subst_crossData, subst_lastRowDelta, subst_coeffZero]
    ipra_scope i sh Δ_ctx shifting [q, F, R, S, N, U, Δ]
    have hEi : Δ_ctx ⊢[PRAAx] inst2 jetEntry i (lastRowDelta q' F' N' Δ') ≐ coeffZero q' F' :=
      (jet_entry _ i).eqTrans (lastRowDelta_lt q' F' N' Δ' i hi)
    exact (binomial_cross_at jetEntry jetEntry q' F' R' S' _ U' N' i).eqTrans
      ((scalar_right_congr q' F' _ ((mul_pair_congr q' F' R' S' hEi (.eqRefl _)).eqTrans
        (empty_left_product q' F' R' S' _))).eqTrans (scalar_zero_vec q' F' _))
  have hEN : Γ ⊢[PRAAx] inst2 jetEntry N E ≐ Δ :=
    (jet_entry E N).eqTrans (lastRowDelta_self q F N Δ)
  have hU0 : Γ ⊢[PRAAx] inst2 jetEntry (monus N N) U ≐ entry U zero :=
    (jet_entry U (monus N N)).eqTrans (entry_congr (.eqRefl U) (le_refl N))
  have htop : Γ ⊢[PRAAx] inst2 (binomialCross jetEntry jetEntry) N (crossData q F R S E U N) ≐
      coeffMul q F R S (entry U zero) Δ := by
    refine (binomial_cross_at jetEntry jetEntry q F R S E U N N).eqTrans ?_
    ipra_rw [binom_self' N] using [subst_coeffScale]
    exact (scalar_right_congr q F one
      ((mul_pair_congr q F R S hEN hU0).eqTrans (coeff_mul_comm q F R S Δ (entry U zero) hq hF))).eqTrans
      (one_product q F R S (entry U zero) Δ hq)
  exact (sum_congr q F hlow htop).eqTrans (zero_add_product q F R S (entry U zero) Δ hq)

theorem jet_mul_lastRowDelta_lt (q F R S N U Δ m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ N) U (lastRowDelta q F N Δ)) m ≐ coeffZero q F := by
  let E := lastRowDelta q F N Δ
  have hm_succ : Γ ⊢[PRAAx] lt m (succ N) := Common.lt_succ_of_le (le_of_lt hm)
  refine (entry_congr (jet_mul_comm q F R S (succ N) U E hq hF) (.eqRefl m)).eqTrans ?_
  refine (jet_mul_at q F R S (succ N) E U m hm_succ).eqTrans ?_
  refine fold_zero (crossBody jetEntry jetEntry) q F (succ m) _ ?_
  dsimp only [E]
  ipra_enter [hi] with [hm] using [subst_crossData, subst_lastRowDelta, subst_coeffZero]
  ipra_scope i sh Δ_ctx shifting [q, F, R, S, N, U, Δ, m]
  have hiN : Δ_ctx ⊢[PRAAx] lt i N' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have hEi : Δ_ctx ⊢[PRAAx] inst2 jetEntry i (lastRowDelta q' F' N' Δ') ≐ coeffZero q' F' :=
    (jet_entry _ i).eqTrans (lastRowDelta_lt q' F' N' Δ' i hiN)
  exact (cross_at jetEntry jetEntry q' F' R' S' _ U' m' i).eqTrans
    ((mul_pair_congr q' F' R' S' hEi (.eqRefl _)).eqTrans (empty_left_product q' F' R' S' _))

theorem jet_mul_lastRowDelta_self (q F R S N U Δ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ N) U (lastRowDelta q F N Δ)) N ≐
      coeffMul q F R S (entry U zero) Δ := by
  let E := lastRowDelta q F N Δ
  have hN_succ : Γ ⊢[PRAAx] lt N (succ N) := Common.lt_succ_of_le (le_refl N)
  refine (entry_congr (jet_mul_comm q F R S (succ N) U E hq hF) (.eqRefl N)).eqTrans ?_
  refine (jet_mul_at q F R S (succ N) E U N hN_succ).eqTrans ?_
  unfold cauchy
  refine (coeff_sum_succ (crossBody jetEntry jetEntry) q F N _).eqTrans ?_
  have hlow : Γ ⊢[PRAAx] coeffSum (crossBody jetEntry jetEntry) q F N
      (crossData q F R S E U N) ≐ coeffZero q F := by
    refine fold_zero (crossBody jetEntry jetEntry) q F N _ ?_
    dsimp only [E]
    ipra_enter [hi] using [subst_crossData, subst_lastRowDelta, subst_coeffZero]
    ipra_scope i sh Δ_ctx shifting [q, F, R, S, N, U, Δ]
    have hEi : Δ_ctx ⊢[PRAAx] inst2 jetEntry i (lastRowDelta q' F' N' Δ') ≐ coeffZero q' F' :=
      (jet_entry _ i).eqTrans (lastRowDelta_lt q' F' N' Δ' i hi)
    exact (cross_at jetEntry jetEntry q' F' R' S' _ U' N' i).eqTrans
      ((mul_pair_congr q' F' R' S' hEi (.eqRefl _)).eqTrans (empty_left_product q' F' R' S' _))
  have hEN : Γ ⊢[PRAAx] inst2 jetEntry N E ≐ Δ :=
    (jet_entry E N).eqTrans (lastRowDelta_self q F N Δ)
  have hU0 : Γ ⊢[PRAAx] inst2 jetEntry (monus N N) U ≐ entry U zero :=
    (jet_entry U (monus N N)).eqTrans (entry_congr (.eqRefl U) (le_refl N))
  have htop : Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) N (crossData q F R S E U N) ≐
      coeffMul q F R S (entry U zero) Δ :=
    (cross_at jetEntry jetEntry q F R S E U N N).eqTrans
      ((mul_pair_congr q F R S hEN hU0).eqTrans (coeff_mul_comm q F R S Δ (entry U zero) hq hF))
  exact (sum_congr q F hlow htop).eqTrans (zero_add_product q F R S (entry U zero) Δ hq)

theorem tableMul_initial_unit_of_units (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (tableMul q F R S N A B) zero ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  refine (table_mul_at q F R S N A B zero hN).eqTrans ?_
  unfold binomialConvolution
  refine (coeff_sum_succ (binomialCross jetEntry jetEntry) q F zero _).eqTrans ?_
  have hA0 : Γ ⊢[PRAAx] inst2 jetEntry zero A ≐ coeffUnit q F R S :=
    (jet_entry A zero).eqTrans hA
  have hB0 : Γ ⊢[PRAAx] inst2 jetEntry (monus zero zero) B ≐ coeffUnit q F R S :=
    (jet_entry B (monus zero zero)).eqTrans
      ((entry_congr (.eqRefl B) (monus_zero zero)).eqTrans hB)
  have h0 : Γ ⊢[PRAAx] inst2 (binomialCross jetEntry jetEntry) zero (crossData q F R S A B zero) ≐
      coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S) := by
    refine (binomial_cross_at jetEntry jetEntry q F R S A B zero zero).eqTrans ?_
    ipra_rw [binom_zero' zero] using [subst_coeffScale]
    exact (scalar_right_congr q F one (mul_pair_congr q F R S hA0 hB0)).eqTrans
      (one_product q F R S _ _ pos)
  exact (sum_congr q F (coeff_sum_zero _ q F _) h0).eqTrans
    ((zero_add_product q F R S _ _ pos).eqTrans (unit_square q F R S hq hF hR))

theorem jet_mul_initial_unit (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) zero ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_at q F R S N A B zero hN).eqTrans ?_
  unfold cauchy
  refine (coeff_sum_succ (crossBody jetEntry jetEntry) q F zero _).eqTrans ?_
  have hA0 : Γ ⊢[PRAAx] inst2 jetEntry zero A ≐ coeffUnit q F R S :=
    (jet_entry A zero).eqTrans hA
  have hB0 : Γ ⊢[PRAAx] inst2 jetEntry (monus zero zero) B ≐ coeffUnit q F R S :=
    (jet_entry B (monus zero zero)).eqTrans
      ((entry_congr (.eqRefl B) (monus_zero zero)).eqTrans hB)
  have h0 : Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) zero (crossData q F R S A B zero) ≐
      coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S) :=
    (cross_at jetEntry jetEntry q F R S A B zero zero).eqTrans (mul_pair_congr q F R S hA0 hB0)
  exact (sum_congr q F (coeff_sum_zero _ q F _) h0).eqTrans
    ((zero_add_product q F R S _ _ pos).eqTrans (unit_square q F R S hq hF hR))

end LastRowPerturbation

/-! ## Section 2: General Truncation Sharpness in `TableRing` and `OrdinaryRing` -/

section GeneralTruncationSharpness

open TableRing OrdinaryRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_pred_scale_product_zero (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let P := coeffMul q F R S A B
    Γ ⊢[PRAAx] coeffAdd q F P (coeffScale q F (pred q) P) ≐ coeffZero q F := by
  intro P
  have h1q : Γ ⊢[PRAAx] one + pred q ≐ q :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred q ≐ succ (pred q)).eqTrans (Common.pos_of_one_le hq).eqSymm
  refine (sum_congr q F (one_product q F R S A B hq).eqSymm (.eqRefl _)).eqTrans ?_
  refine (scalar_add_vec q F one (pred q) P hq).eqSymm.eqTrans ?_
  ipra_rw [h1q] using [subst_coeffScale]
  have hqp := Common.pos_of_one_le hq
  exact ModularCoefficients.coeff_scale_dvd q F q P hq
    ((congrAp2 remF hqp hqp).eqTrans (dvd_self (pred q)))

omit [ModularCoefficients] in
private theorem cancel_unit_factor (q F R S U₀ W Δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hU : Γ ⊢[PRAAx] coeffMul q F R S U₀ W ≐ coeffUnit q F R S)
    (hz : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffMul q F R S U₀ Δ) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) Δ ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  let u := coeffUnit q F R S
  have hW_mul : Γ ⊢[PRAAx] coeffMul q F R S W (coeffMul q F R S u (coeffMul q F R S U₀ Δ)) ≐
      coeffZero q F :=
    (mul_pair_congr q F R S (.eqRefl W) hz).eqTrans (empty_product q F R S W)
  have hassoc : Γ ⊢[PRAAx] coeffMul q F R S W (coeffMul q F R S u (coeffMul q F R S U₀ Δ)) ≐
      coeffMul q F R S u Δ :=
    (coeff_mul_assoc q F R S W u (coeffMul q F R S U₀ Δ) hq hF hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S (coeff_mul_comm q F R S W u pos hF) (.eqRefl _)).eqTrans
        ((coeff_mul_assoc q F R S u W (coeffMul q F R S U₀ Δ) hq hF hR).eqTrans
          ((mul_pair_congr q F R S (.eqRefl u)
            ((coeff_mul_assoc q F R S W U₀ Δ hq hF hR).eqSymm.eqTrans
              (mul_pair_congr q F R S
                ((coeff_mul_comm q F R S W U₀ pos hF).eqTrans hU) (.eqRefl Δ)))).eqTrans
            ((coeff_mul_assoc q F R S u u Δ hq hF hR).eqSymm.eqTrans
              (mul_pair_congr q F R S (unit_square q F R S hq hF hR) (.eqRefl Δ))))))
  exact hassoc.eqSymm.eqTrans hW_mul

/-- **Divided-Power Table Truncation Sharpness Theorem**:
If `ofTable c' L = ofTable c' U * ofTable c' V` at length `M = succ c.N` and `U(0)` has an inverse
`W`, then perturbing `V` at row `c.N` by any `Δ` with `coeffUnit * Δ ≠ 0` preserves equality on all
rows `m < c.N` while breaking equality at the final row `c.N`. -/
theorem table_eq_perturbation_sharp (c : TableContext Γ) (L U V W Δ : PTm n)
    (heq :
      let c' := atLength c (succ c.N)
      ofTable c' L = ofTable c' U * ofTable c' V)
    (hU : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (entry U zero) W ≐ coeffUnit c.q c.F c.R c.S)
    (hΔ : Γ ⊢[PRAAx] neg
      (coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) Δ ≐ coeffZero c.q c.F)) :
    let c' := atLength c (succ c.N)
    let R_unpert := tableMul c.q c.F c.R c.S (succ c.N) U V
    let R_pert := tableMul c.q c.F c.R c.S (succ c.N) U (perturbLastRow c.q c.F c.N V Δ)
    Γ ⊢[PRAAx]
      (reduceTable c' L ≐ reduceTable c' R_unpert) ⋏
      Fm.all (lt (var 0) (Syn.shift c.N) ⟶
        entry (Syn.shift (reduceTable c' L)) (var 0) ≐
          entry (Syn.shift (reduceTable c' R_pert)) (var 0)) ⋏
      neg (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) ⋏
      neg (reduceTable c' L ≐ reduceTable c' R_pert) := by
  intro c' R_unpert R_pert
  let M := succ c.N
  let E := lastRowDelta c.q c.F c.N Δ
  let P_E := tableMul c.q c.F c.R c.S M U E
  have pos := table_modulus_pos c
  have hunpert : Γ ⊢[PRAAx] reduceTable c' L ≐ reduceTable c' R_unpert :=
    (of_table_eq c').1 heq
  have hpert_ring : ofTable c' R_pert = ofTable c' L + ofTable c' P_E := by
    change ofTable c' U * (ofTable c' V + ofTable c' E) = ofTable c' L + ofTable c' U * ofTable c' E
    rw [_root_.mul_add, ← heq]
  have hpert_red : Γ ⊢[PRAAx] reduceTable c' R_pert ≐
      jetAdd c.q c.F M (reduceTable c' L) (reduceTable c' P_E) :=
    ((of_table_eq c').1 hpert_ring).eqTrans (reduce_table_add c' L P_E)
  have hprefix : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c.N) ⟶
      entry (Syn.shift (reduceTable c' L)) (var 0) ≐
        entry (Syn.shift (reduceTable c' R_pert)) (var 0)) := by
    let q0 := c.q
    let F0 := c.F
    let R0 := c.R
    let S0 := c.S
    let N0 := c.N
    have hF0 : Γ ⊢[PRAAx] le one F0 := c.hF
    change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N0) ⟶
      entry (Syn.shift (jetAct q0 F0 R0 S0 (succ N0) (coeffUnit q0 F0 R0 S0) L)) (var 0) ≐
        entry (Syn.shift (jetAct q0 F0 R0 S0 (succ N0) (coeffUnit q0 F0 R0 S0)
          (tableMul q0 F0 R0 S0 (succ N0) U (perturbLastRow q0 F0 N0 V Δ)))) (var 0))
    have hpr : Γ ⊢[PRAAx]
        jetAct q0 F0 R0 S0 (succ N0) (coeffUnit q0 F0 R0 S0)
          (tableMul q0 F0 R0 S0 (succ N0) U (perturbLastRow q0 F0 N0 V Δ)) ≐
        jetAdd q0 F0 (succ N0)
          (jetAct q0 F0 R0 S0 (succ N0) (coeffUnit q0 F0 R0 S0) L)
          (jetAct q0 F0 R0 S0 (succ N0) (coeffUnit q0 F0 R0 S0)
            (tableMul q0 F0 R0 S0 (succ N0) U (lastRowDelta q0 F0 N0 Δ))) := hpert_red
    ipra_enter [hm] with [pos, hF0, hpr] using
      [subst_entry, subst_jetAdd, subst_jetAct, subst_tableMul,
       subst_perturbLastRow, subst_lastRowDelta, subst_coeffUnit]
    ipra_scope m sh Δ_ctx shifting [q0, F0, R0, S0, N0, L, U, V, Δ]
    have hm_succ : Δ_ctx ⊢[PRAAx] lt m (succ N0') := Common.lt_succ_of_le (le_of_lt hm)
    let u' := coeffUnit q0' F0' R0' S0'
    let P_E' := tableMul q0' F0' R0' S0' (succ N0') U' (lastRowDelta q0' F0' N0' Δ')
    have hPE_m : Δ_ctx ⊢[PRAAx] entry (jetAct q0' F0' R0' S0' (succ N0') u' P_E') m ≐ coeffZero q0' F0' :=
      (jet_act_at q0' F0' R0' S0' (succ N0') u' P_E' m hm_succ).eqTrans
        ((mul_pair_congr q0' F0' R0' S0' (.eqRefl u')
          (table_mul_lastRowDelta_lt q0' F0' R0' S0' N0' U' Δ' m pos hF0 hm)).eqTrans
          (empty_product q0' F0' R0' S0' u'))
    have hL_m := jet_act_at q0' F0' R0' S0' (succ N0') u' L' m hm_succ
    exact ((entry_congr hpr (.eqRefl m)).eqTrans
      ((jet_add_at q0' F0' (succ N0') _ _ m hm_succ).eqTrans
        ((add_comm_vec q0' F0' _ _).eqTrans
          ((sum_congr q0' F0' hPE_m hL_m).eqTrans
            ((zero_add_product q0' F0' R0' S0' u' (entry L' m) pos).eqTrans hL_m.eqSymm))))).eqSymm
  have hsub_ring : ofTable c' P_E =
      ofTable c' (jetAdd c.q c.F M R_pert (jetScale c.q c.F M (pred c.q) L)) := by
    change ofTable c' P_E = ofTable c' R_pert + -ofTable c' L
    rw [hpert_ring]
    ring
  have hsub_red : Γ ⊢[PRAAx] reduceTable c' P_E ≐
      jetAdd c.q c.F M (reduceTable c' R_pert) (jetScale c.q c.F M (pred c.q) (reduceTable c' L)) :=
    ((of_table_eq c').1 hsub_ring).eqTrans
      ((reduce_table_add c' R_pert _).eqTrans
        (jet_add_congr c.q c.F M (.eqRefl _) (reduce_table_scale c' (pred c.q) L)))
  have hN_succ : Γ ⊢[PRAAx] lt c.N M := Common.lt_succ_of_le (le_refl c.N)
  have hne_N : Γ ⊢[PRAAx] neg (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) := by
    refine .impI ?_
    let Δ_ctx : List (Fm PTm n) := (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) :: Γ
    have hLN : Δ_ctx ⊢[PRAAx] entry (reduceTable c' L) c.N ≐
        coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) (entry L c.N) :=
      jet_act_at c.q c.F c.R c.S M _ L c.N hN_succ.wk
    have hrhs0 : Δ_ctx ⊢[PRAAx]
        entry (jetAdd c.q c.F M (reduceTable c' R_pert)
          (jetScale c.q c.F M (pred c.q) (reduceTable c' L))) c.N ≐ coeffZero c.q c.F :=
      (jet_add_at c.q c.F M _ _ c.N hN_succ.wk).eqTrans
        ((sum_congr c.q c.F (Prf.hyp0.eqSymm.eqTrans hLN)
          ((jet_scale_at c.q c.F M (pred c.q) _ c.N hN_succ.wk).eqTrans
            (scalar_right_congr c.q c.F (pred c.q) hLN))).eqTrans
          (add_pred_scale_product_zero c.q c.F c.R c.S _ _ pos.wk))
    have hlhs : Δ_ctx ⊢[PRAAx] entry (reduceTable c' P_E) c.N ≐
        coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
          (coeffMul c.q c.F c.R c.S (entry U zero) Δ) :=
      (jet_act_at c.q c.F c.R c.S M _ P_E c.N hN_succ.wk).eqTrans
        (mul_pair_congr c.q c.F c.R c.S (.eqRefl _)
          (table_mul_lastRowDelta_self c.q c.F c.R c.S c.N U Δ pos.wk c.hF.wk))
    have hprod0 : Δ_ctx ⊢[PRAAx]
        coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
          (coeffMul c.q c.F c.R c.S (entry U zero) Δ) ≐ coeffZero c.q c.F :=
      hlhs.eqSymm.eqTrans ((entry_congr hsub_red.wk (.eqRefl c.N)).eqTrans hrhs0)
    exact hΔ.wk.impE (cancel_unit_factor c.q c.F c.R c.S (entry U zero) W Δ
      c.hq.wk c.hF.wk c.hR.wk hU.wk hprod0)
  have hne_seq : Γ ⊢[PRAAx] neg (reduceTable c' L ≐ reduceTable c' R_pert) :=
    .impI (hne_N.wk.impE (entry_congr Prf.hyp0 (.eqRefl c.N)))
  exact .andI hunpert (.andI hprefix (.andI hne_N hne_seq))

/-- **Ordinary Cauchy Jet Truncation Sharpness Theorem**:
If `ofJet c' L = ofJet c' U * ofJet c' V` at length `M = succ d` and `U(0)` has an inverse `W`,
then perturbing `V` at row `d` by any `Δ` with `coeffUnit * Δ ≠ 0` preserves equality on all rows
`m < d` while breaking equality at the final row `d`. -/
theorem jet_eq_perturbation_sharp (q F R S d L U V W Δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (heq :
      let c' : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
      ofJet c' L = ofJet c' U * ofJet c' V)
    (hU : Γ ⊢[PRAAx] coeffMul q F R S (entry U zero) W ≐ coeffUnit q F R S)
    (hΔ : Γ ⊢[PRAAx] neg
      (coeffMul q F R S (coeffUnit q F R S) Δ ≐ coeffZero q F)) :
    let c' : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let R_unpert := jetMul q F R S (succ d) U V
    let R_pert := jetMul q F R S (succ d) U (perturbLastRow q F d V Δ)
    Γ ⊢[PRAAx]
      (reduceTable c' L ≐ reduceTable c' R_unpert) ⋏
      Fm.all (lt (var 0) (Syn.shift d) ⟶
        entry (Syn.shift (reduceTable c' L)) (var 0) ≐
          entry (Syn.shift (reduceTable c' R_pert)) (var 0)) ⋏
      neg (entry (reduceTable c' L) d ≐ entry (reduceTable c' R_pert) d) ⋏
      neg (reduceTable c' L ≐ reduceTable c' R_pert) := by
  intro c' R_unpert R_pert
  let M := succ d
  let E := lastRowDelta q F d Δ
  let P_E := jetMul q F R S M U E
  have pos := le_trans Common.one_le_two hq
  have hunpert : Γ ⊢[PRAAx] reduceTable c' L ≐ reduceTable c' R_unpert :=
    (of_jet_eq c').1 heq
  have hpert_ring : ofJet c' R_pert = ofJet c' L + ofJet c' P_E := by
    change ofJet c' U * (ofJet c' V + ofJet c' E) = ofJet c' L + ofJet c' U * ofJet c' E
    rw [_root_.mul_add, ← heq]
  have hpert_red : Γ ⊢[PRAAx] reduceTable c' R_pert ≐
      jetAdd q F M (reduceTable c' L) (reduceTable c' P_E) :=
    ((of_jet_eq c').1 hpert_ring).eqTrans (reduce_table_add c' L P_E)
  have hprefix : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift (reduceTable c' L)) (var 0) ≐
        entry (Syn.shift (reduceTable c' R_pert)) (var 0)) := by
    change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift (jetAct q F R S (succ d) (coeffUnit q F R S) L)) (var 0) ≐
        entry (Syn.shift (jetAct q F R S (succ d) (coeffUnit q F R S)
          (jetMul q F R S (succ d) U (perturbLastRow q F d V Δ)))) (var 0))
    have hpr : Γ ⊢[PRAAx]
        jetAct q F R S (succ d) (coeffUnit q F R S)
          (jetMul q F R S (succ d) U (perturbLastRow q F d V Δ)) ≐
        jetAdd q F (succ d)
          (jetAct q F R S (succ d) (coeffUnit q F R S) L)
          (jetAct q F R S (succ d) (coeffUnit q F R S)
            (jetMul q F R S (succ d) U (lastRowDelta q F d Δ))) := hpert_red
    ipra_enter [hm] with [pos, hF, hpr] using
      [subst_entry, subst_jetAdd, subst_jetAct, subst_jetMul,
       subst_perturbLastRow, subst_lastRowDelta, subst_coeffUnit]
    ipra_scope m sh Δ_ctx shifting [q, F, R, S, d, L, U, V, Δ]
    have hm_succ : Δ_ctx ⊢[PRAAx] lt m (succ d') := Common.lt_succ_of_le (le_of_lt hm)
    let u' := coeffUnit q' F' R' S'
    let P_E' := jetMul q' F' R' S' (succ d') U' (lastRowDelta q' F' d' Δ')
    have hPE_m : Δ_ctx ⊢[PRAAx] entry (jetAct q' F' R' S' (succ d') u' P_E') m ≐ coeffZero q' F' :=
      (jet_act_at q' F' R' S' (succ d') u' P_E' m hm_succ).eqTrans
        ((mul_pair_congr q' F' R' S' (.eqRefl u')
          (jet_mul_lastRowDelta_lt q' F' R' S' d' U' Δ' m pos hF hm)).eqTrans
          (empty_product q' F' R' S' u'))
    have hL_m := jet_act_at q' F' R' S' (succ d') u' L' m hm_succ
    exact ((entry_congr hpr (.eqRefl m)).eqTrans
      ((jet_add_at q' F' (succ d') _ _ m hm_succ).eqTrans
        ((add_comm_vec q' F' _ _).eqTrans
          ((sum_congr q' F' hPE_m hL_m).eqTrans
            ((zero_add_product q' F' R' S' u' (entry L' m) pos).eqTrans hL_m.eqSymm))))).eqSymm
  have hsub_ring : ofJet c' P_E =
      ofJet c' (jetAdd q F M R_pert (jetScale q F M (pred q) L)) := by
    change ofJet c' P_E = ofJet c' R_pert + -ofJet c' L
    rw [hpert_ring]
    ring
  have hsub_red : Γ ⊢[PRAAx] reduceTable c' P_E ≐
      jetAdd q F M (reduceTable c' R_pert) (jetScale q F M (pred q) (reduceTable c' L)) :=
    ((of_jet_eq c').1 hsub_ring).eqTrans
      ((reduce_table_add c' R_pert _).eqTrans
        (jet_add_congr q F M (.eqRefl _) (reduce_table_scale c' (pred q) L)))
  have hd_succ : Γ ⊢[PRAAx] lt d M := Common.lt_succ_of_le (le_refl d)
  have hne_d : Γ ⊢[PRAAx] neg (entry (reduceTable c' L) d ≐ entry (reduceTable c' R_pert) d) := by
    refine .impI ?_
    let Δ_ctx : List (Fm PTm n) := (entry (reduceTable c' L) d ≐ entry (reduceTable c' R_pert) d) :: Γ
    have hLd : Δ_ctx ⊢[PRAAx] entry (reduceTable c' L) d ≐
        coeffMul q F R S (coeffUnit q F R S) (entry L d) :=
      jet_act_at q F R S M _ L d hd_succ.wk
    have hrhs0 : Δ_ctx ⊢[PRAAx]
        entry (jetAdd q F M (reduceTable c' R_pert)
          (jetScale q F M (pred q) (reduceTable c' L))) d ≐ coeffZero q F :=
      (jet_add_at q F M _ _ d hd_succ.wk).eqTrans
        ((sum_congr q F (Prf.hyp0.eqSymm.eqTrans hLd)
          ((jet_scale_at q F M (pred q) _ d hd_succ.wk).eqTrans
            (scalar_right_congr q F (pred q) hLd))).eqTrans
          (add_pred_scale_product_zero q F R S _ _ pos.wk))
    have hlhs : Δ_ctx ⊢[PRAAx] entry (reduceTable c' P_E) d ≐
        coeffMul q F R S (coeffUnit q F R S)
          (coeffMul q F R S (entry U zero) Δ) :=
      (jet_act_at q F R S M _ P_E d hd_succ.wk).eqTrans
        (mul_pair_congr q F R S (.eqRefl _)
          (jet_mul_lastRowDelta_self q F R S d U Δ pos.wk hF.wk))
    have hprod0 : Δ_ctx ⊢[PRAAx]
        coeffMul q F R S (coeffUnit q F R S)
          (coeffMul q F R S (entry U zero) Δ) ≐ coeffZero q F :=
      hlhs.eqSymm.eqTrans ((entry_congr hsub_red.wk (.eqRefl d)).eqTrans hrhs0)
    exact hΔ.wk.impE (cancel_unit_factor q F R S (entry U zero) W Δ
      hq.wk hF.wk hR.wk hU.wk hprod0)
  have hne_seq : Γ ⊢[PRAAx] neg (reduceTable c' L ≐ reduceTable c' R_pert) :=
    .impI (hne_d.wk.impE (entry_congr Prf.hyp0 (.eqRefl d)))
  exact .andI hunpert (.andI hprefix (.andI hne_d hne_seq))

end GeneralTruncationSharpness

/-! ## Section 3: Euler Theta Sharpness on Raw Divided-Power Tables and Weighted Ordinary Series -/

section EulerThetaSharpness

open TableRing OrdinaryRing Euler
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedDeterminant (residue_word_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading (power_digit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Divided-power denominator table `1 - X(r z) X(s z)` at length `succ c.N`. -/
def curveThetaDenTable (c : TableContext Γ) (X r s : PTm n) : PTm n :=
  let M := succ c.N
  let D := jetRescale c.q c.F c.R c.S M
  jetAdd c.q c.F M (jetUnit c.q c.F c.R c.S M)
    (jetScale c.q c.F M (pred c.q) (tableMul c.q c.F c.R c.S M (D r X) (D s X)))

/-- Ordinary Cauchy denominator jet `1 - X(r z) X(s z)` at length `succ c.N`. -/
def weightedThetaDenJet (c : TableContext Γ) (X r s : PTm n) : PTm n :=
  let M := succ c.N
  let Z := jetRescale c.q c.F c.R c.S M
  jetAdd c.q c.F M (jetUnit c.q c.F c.R c.S M)
    (jetScale c.q c.F M (pred c.q) (jetMul c.q c.F c.R c.S M (Z r X) (Z s X)))

/-- **Four-Speed Divided-Power Theta Addition & Last-Row Perturbation Sharpness (`tests/euler_theta.py`
`test_addition`)**:
In embedded iPRA (`Γ ⊢[PRAAx]`), `F_{r+s} F_{r-s} = (F_r² F_s²) · (1 - X_r X_s)` holds on all
`succ c.N` rows, whereas perturbing the last row `c.N` of `1 - X_r X_s` by any `Δ` with
`coeffUnit * Δ ≠ 0` preserves equality on rows `< c.N` and breaks row `c.N`. -/
theorem curve_theta_addition_sharp (c : TableContext Γ) (a b r s Δ : PTm n)
    (hΔ : Γ ⊢[PRAAx] neg
      (coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) Δ ≐ coeffZero c.q c.F)) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let c' := atLength c M
    let X := sequence readX M H
    let T := sequence readT M H
    let plus := coeffAdd c.q c.F r s
    let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
    let D := jetRescale c.q c.F c.R c.S M
    let mul := tableMul c.q c.F c.R c.S M
    let L := mul (D plus T) (D minus T)
    let U := mul (mul (D r T) (D r T)) (mul (D s T) (D s T))
    let V := curveThetaDenTable c X r s
    let R_unpert := mul U V
    let R_pert := mul U (perturbLastRow c.q c.F c.N V Δ)
    Γ ⊢[PRAAx]
      (reduceTable c' L ≐ reduceTable c' R_unpert) ⋏
      Fm.all (lt (var 0) (Syn.shift c.N) ⟶
        entry (Syn.shift (reduceTable c' L)) (var 0) ≐
          entry (Syn.shift (reduceTable c' R_pert)) (var 0)) ⋏
      neg (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) ⋏
      neg (reduceTable c' L ≐ reduceTable c' R_pert) := by
  intro H M c' X T plus minus D mul L U V R_unpert R_pert
  have h0M : Γ ⊢[PRAAx] lt zero M := Common.lt_succ_of_le (zero_le c.N)
  have hFr0 : Γ ⊢[PRAAx] entry (D r T) zero ≐ coeffUnit c.q c.F c.R c.S :=
    (curve_theta_rescaled_initial c r a b).2
  have hFs0 : Γ ⊢[PRAAx] entry (D s T) zero ≐ coeffUnit c.q c.F c.R c.S :=
    (curve_theta_rescaled_initial c s a b).2
  have hFr2_0 := tableMul_initial_unit_of_units c.q c.F c.R c.S M (D r T) (D r T) c.hq c.hF c.hR h0M hFr0 hFr0
  have hFs2_0 := tableMul_initial_unit_of_units c.q c.F c.R c.S M (D s T) (D s T) c.hq c.hF c.hR h0M hFs0 hFs0
  have hU0 := tableMul_initial_unit_of_units c.q c.F c.R c.S M _ _ c.hq c.hF c.hR h0M hFr2_0 hFs2_0
  have hU_inv : Γ ⊢[PRAAx]
      coeffMul c.q c.F c.R c.S (entry U zero) (coeffUnit c.q c.F c.R c.S) ≐
        coeffUnit c.q c.F c.R c.S :=
    (mul_pair_congr c.q c.F c.R c.S hU0 (.eqRefl _)).eqTrans (unit_square c.q c.F c.R c.S c.hq c.hF c.hR)
  have hring : ofTable c' L = ofTable c' U * ofTable c' V := by
    have hadd := curve_theta_addition c a b r s
    have hL_eq : ofTable c' L = ofTable c' (D plus T) * ofTable c' (D minus T) := rfl
    have hU_eq : ofTable c' U = ofTable c' (D r T) ^ 2 * ofTable c' (D s T) ^ 2 := by
      change (ofTable c' (D r T) * ofTable c' (D r T)) *
        (ofTable c' (D s T) * ofTable c' (D s T)) = _
      ring
    have hV_eq : ofTable c' V = den (ofTable c' (D r X)) (ofTable c' (D s X)) := by
      change (1 : Carrier c') + -(ofTable c' (D r X) * ofTable c' (D s X)) =
        1 - ofTable c' (D r X) * ofTable c' (D s X)
      ring
    rw [hL_eq, hU_eq, hV_eq]
    exact hadd
  exact table_eq_perturbation_sharp c L U V (coeffUnit c.q c.F c.R c.S) Δ hring hU_inv hΔ

/-- **Four-Speed Weighted Ordinary-Jet Theta Addition & Last-Row Perturbation Sharpness**:
For any diagonal multiplicative weight system `w` starting at `1` (`inst2 w zero t ≐ one` —
including factorial-cleared / translated curve series), `f(r+s) f(r-s) = (f(r)² f(s)²) · (1 - X_r X_s)`
holds on all `succ c.N` ordinary coefficients, whereas perturbing coefficient `c.N` of `1 - X_r X_s`
by any `Δ` with `coeffUnit * Δ ≠ 0` preserves agreement below `c.N` and breaks coefficient `c.N`. -/
theorem weighted_theta_addition_sharp (c : TableContext Γ) (w : PTm 2) (t a b r s Δ : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let M := succ c.N
      let W := jetWeights w c.q c.F M t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S M X Y) ≐ jetMul c.q c.F c.R c.S M (W X) (W Y))
    (hΔ : Γ ⊢[PRAAx] neg
      (coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) Δ ≐ coeffZero c.q c.F)) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let c' := atLength c M
    let W := jetWeights w c.q c.F M t
    let X := W (sequence readX M H)
    let T := W (sequence readT M H)
    let plus := coeffAdd c.q c.F r s
    let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
    let Z := jetRescale c.q c.F c.R c.S M
    let mul := jetMul c.q c.F c.R c.S M
    let L := mul (Z plus T) (Z minus T)
    let U := mul (mul (Z r T) (Z r T)) (mul (Z s T) (Z s T))
    let V := weightedThetaDenJet c X r s
    let R_unpert := mul U V
    let R_pert := mul U (perturbLastRow c.q c.F c.N V Δ)
    Γ ⊢[PRAAx]
      (reduceTable c' L ≐ reduceTable c' R_unpert) ⋏
      Fm.all (lt (var 0) (Syn.shift c.N) ⟶
        entry (Syn.shift (reduceTable c' L)) (var 0) ≐
          entry (Syn.shift (reduceTable c' R_pert)) (var 0)) ⋏
      neg (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) ⋏
      neg (reduceTable c' L ≐ reduceTable c' R_pert) := by
  intro H M c' W X T plus minus Z mul L U V R_unpert R_pert
  have pos := table_modulus_pos c
  have h0M : Γ ⊢[PRAAx] lt zero M := Common.lt_succ_of_le (zero_le c.N)
  have hT_raw0 : Γ ⊢[PRAAx] entry (sequence readT M H) zero ≐ coeffUnit c.q c.F c.R c.S :=
    (curve_theta_initial c a b).2
  have hT0 : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit c.q c.F c.R c.S := by
    refine (jet_weights_at w c.q c.F M t (sequence readT M H) zero h0M).eqTrans ?_
    ipra_rw [hw] using [subst_coeffScale]
    exact (scalar_right_congr c.q c.F one
      (hT_raw0.eqTrans (unit_square c.q c.F c.R c.S c.hq c.hF c.hR).eqSymm)).eqTrans
      ((one_product c.q c.F c.R c.S _ _ pos).eqTrans (unit_square c.q c.F c.R c.S c.hq c.hF c.hR))
  have hZT0 (z : PTm n) : Γ ⊢[PRAAx] entry (Z z T) zero ≐ coeffUnit c.q c.F c.R c.S :=
    (jet_rescale_at c.q c.F c.R c.S M z T zero h0M).eqTrans
      ((mul_pair_congr c.q c.F c.R c.S (coeff_power_zero c.q c.F c.R c.S z) hT0).eqTrans
        (unit_square c.q c.F c.R c.S c.hq c.hF c.hR))
  have hFr2_0 := jet_mul_initial_unit c.q c.F c.R c.S M (Z r T) (Z r T) c.hq c.hF c.hR h0M (hZT0 r) (hZT0 r)
  have hFs2_0 := jet_mul_initial_unit c.q c.F c.R c.S M (Z s T) (Z s T) c.hq c.hF c.hR h0M (hZT0 s) (hZT0 s)
  have hU0 := jet_mul_initial_unit c.q c.F c.R c.S M _ _ c.hq c.hF c.hR h0M hFr2_0 hFs2_0
  have hU_inv : Γ ⊢[PRAAx]
      coeffMul c.q c.F c.R c.S (entry U zero) (coeffUnit c.q c.F c.R c.S) ≐
        coeffUnit c.q c.F c.R c.S :=
    (mul_pair_congr c.q c.F c.R c.S hU0 (.eqRefl _)).eqTrans
      (unit_square c.q c.F c.R c.S c.hq c.hF c.hR)
  have hring : ofJet c' L = ofJet c' U * ofJet c' V := by
    have hadd := weighted_theta_addition c w t a b r s hw hm
    have hL_eq : ofJet c' L = ofJet c' (Z plus T) * ofJet c' (Z minus T) := rfl
    have hU_eq : ofJet c' U = ofJet c' (Z r T) ^ 2 * ofJet c' (Z s T) ^ 2 := by
      change (ofJet c' (Z r T) * ofJet c' (Z r T)) *
        (ofJet c' (Z s T) * ofJet c' (Z s T)) = _
      ring
    have hV_eq : ofJet c' V = den (ofJet c' (Z r X)) (ofJet c' (Z s X)) := by
      change (1 : Jet c') + -(ofJet c' (Z r X) * ofJet c' (Z s X)) =
        1 - ofJet c' (Z r X) * ofJet c' (Z s X)
      ring
    rw [hL_eq, hU_eq, hV_eq]
    exact hadd
  exact jet_eq_perturbation_sharp c.q c.F c.R c.S c.N L U V (coeffUnit c.q c.F c.R c.S) Δ
    c.hq c.hF c.hR hring hU_inv hΔ

section MonicUnitPerturbation

variable [MonicCoefficients] [CoordinateCoefficients]

omit [ModularCoefficients] in
private theorem unit_mul_unit_ne_zero (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] neg
      (coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S) ≐ coeffZero q F) := by
  have h0F : Γ ⊢[PRAAx] lt zero F := lt_of_lt_of_le (le_refl one) hF
  have hu_eq : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S) ≐
      basis q F zero :=
    (unit_square q F R S hq hF hR).eqTrans (MonicCoefficients.unit_basis q F R S hq hF hR)
  have hb0 : Γ ⊢[PRAAx] entry (basis q F zero) zero ≐ one :=
    (residue_word_vector_at q F (pw q zero) zero h0F).eqTrans
      ((power_digit q zero zero hq).eqTrans (eqb_of_eq (.eqRefl zero)))
  have hz0 : Γ ⊢[PRAAx] entry (coeffZero q F) zero ≐ zero := by
    have hsc0 : Γ ⊢[PRAAx] coeffScale q F zero (coeffZero q F) ≐ coeffZero q F :=
      scalar_zero_vec q F zero
    have hz := entry_congr hsc0.eqSymm (.eqRefl zero)
    rw [CoordinateCoefficients.coordinate_scale] at hz
    exact hz.eqTrans
      ((scalar_vector_at q F zero (coeffZero q F) zero h0F).eqTrans
        ((congrAp2 remF (zero_mul _) (.eqRefl q)).eqTrans (rem_zero q)))
  refine .impI ?_
  have h10 : (coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S) ≐ coeffZero q F) :: Γ ⊢[PRAAx]
      one ≐ zero :=
    hb0.wk.eqSymm.eqTrans
      ((entry_congr (hu_eq.wk.eqSymm.eqTrans Prf.hyp0) (.eqRefl zero)).eqTrans hz0.wk)
  exact succ_ne_zero h10

/-- Unconditional `den[-1] += 1` (`Δ = coeffUnit`) sharpness for `curve_theta_addition`
(`tests/euler_theta.py` lines 35–37). -/
theorem curve_theta_addition_unit_perturbation_sharp (c : TableContext Γ) (a b r s : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let c' := atLength c M
    let X := sequence readX M H
    let T := sequence readT M H
    let plus := coeffAdd c.q c.F r s
    let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
    let D := jetRescale c.q c.F c.R c.S M
    let mul := tableMul c.q c.F c.R c.S M
    let L := mul (D plus T) (D minus T)
    let U := mul (mul (D r T) (D r T)) (mul (D s T) (D s T))
    let V := curveThetaDenTable c X r s
    let R_unpert := mul U V
    let R_pert := mul U (perturbLastRow c.q c.F c.N V (coeffUnit c.q c.F c.R c.S))
    Γ ⊢[PRAAx]
      (reduceTable c' L ≐ reduceTable c' R_unpert) ⋏
      Fm.all (lt (var 0) (Syn.shift c.N) ⟶
        entry (Syn.shift (reduceTable c' L)) (var 0) ≐
          entry (Syn.shift (reduceTable c' R_pert)) (var 0)) ⋏
      neg (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) ⋏
      neg (reduceTable c' L ≐ reduceTable c' R_pert) :=
  curve_theta_addition_sharp c a b r s (coeffUnit c.q c.F c.R c.S)
    (unit_mul_unit_ne_zero c.q c.F c.R c.S c.hq c.hF c.hR)

/-- Unconditional `den[-1] += 1` (`Δ = coeffUnit`) sharpness for `weighted_theta_addition`. -/
theorem weighted_theta_addition_unit_perturbation_sharp (c : TableContext Γ)
    (w : PTm 2) (t a b r s : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let M := succ c.N
      let W := jetWeights w c.q c.F M t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S M X Y) ≐ jetMul c.q c.F c.R c.S M (W X) (W Y)) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let c' := atLength c M
    let W := jetWeights w c.q c.F M t
    let X := W (sequence readX M H)
    let T := W (sequence readT M H)
    let plus := coeffAdd c.q c.F r s
    let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
    let Z := jetRescale c.q c.F c.R c.S M
    let mul := jetMul c.q c.F c.R c.S M
    let L := mul (Z plus T) (Z minus T)
    let U := mul (mul (Z r T) (Z r T)) (mul (Z s T) (Z s T))
    let V := weightedThetaDenJet c X r s
    let R_unpert := mul U V
    let R_pert := mul U (perturbLastRow c.q c.F c.N V (coeffUnit c.q c.F c.R c.S))
    Γ ⊢[PRAAx]
      (reduceTable c' L ≐ reduceTable c' R_unpert) ⋏
      Fm.all (lt (var 0) (Syn.shift c.N) ⟶
        entry (Syn.shift (reduceTable c' L)) (var 0) ≐
          entry (Syn.shift (reduceTable c' R_pert)) (var 0)) ⋏
      neg (entry (reduceTable c' L) c.N ≐ entry (reduceTable c' R_pert) c.N) ⋏
      neg (reduceTable c' L ≐ reduceTable c' R_pert) :=
  weighted_theta_addition_sharp c w t a b r s (coeffUnit c.q c.F c.R c.S)
    hw hm (unit_mul_unit_ne_zero c.q c.F c.R c.S c.hq c.hF c.hR)

end MonicUnitPerturbation

end EulerThetaSharpness

end LeanProofs.IPRA.Algebra.DividedPowers
