import IPRADerivations.Algebra.FiniteSeries.IsogenyStep
import IPRADerivations.Foundations.GuardedTotalization

/-! # Perturbed Final Digit and Precision-Loss Sharpness for Isogeny Equations

Embedded iPRA (`Γ ⊢[PRAAx] ...`) formalization of the perturbed-final-digit precision-loss
phenomenon and sharpness of `lt (succ j) k` in the finite isogeny parameter recursion
(`sections/rh_order.tex`, Change 9 `CurveActions`, `tests/isogeny_parameter.py` lines 78–120,
and `tests/lifted_twist.py` lines 74–82):

1. **Final-digit `P`-kernel shift (`finalDigitShift`, `final_digit_killed_by_P`,
   `final_digit_killed_by_P_power`)**:
   For any complementary factor pair `K · P = p • 1` modulo `q = p^k` (`k ≥ 1`),
   `finalDigitShift p k D K = p^{k-1} •_q K` is annihilated by `P` and by `P^m` for every `m ≥ 1`.
2. **Invariance of `isogenyEquation` under final-row perturbation
   (`isogeny_equation_invariant_final_digit`)**:
   For `d ≥ 2`, adding `finalDigitShift p k D K` to the final row `A_d` of any solution `A` of
   `isogenyEquation (pw p k) p D R S d P A E` produces a second solution `A'` of the **exact same**
   `isogenyEquation` agreeing with `A` through degree `d - 1` (`sameThrough A A' (pred d)`), while
   differing from `A` at row `d` whenever `scalarVector p I one K ≠ 0` (`I ≤ D`).
3. **Exact `1`-Digit Precision Loss on `dividedParameter`
   (`isogeny_divided_parameter_precision_loss`)**:
   At double precision `q = p^{2d}` (`d ≥ 2`) under `isogenyReduction` with
   `scalarVector p I one K ≠ 0`:
   - Both `A` and `A'` satisfy `isogenyEquation q p D R S d P _ E` and equal the exact `p`-dilations
     of `Y = dividedParameter q p D d A` and `Y' = dividedParameter q p D d A'`,
   - `Y` and `Y'` **differ** at degree `d` (`neg (entry Y' d ≐ entry Y d)`), recording the
     unavoidable `1`-digit `p`-adic precision loss from multiplication by `P`,
   - Yet their mod-`p` projections **agree** across all degrees `0 ≤ j ≤ d`
     (`projectJet p I (succ d) Y' ≐ projectJet p I (succ d) Y`).
4. **Sharpness of `lt (succ d) k` at `k = succ d` (`isogeny_precision_bound_sharp`)**:
   At `q = p^{d+1}` (`k = succ d`, one `p`-adic digit fewer than `lt (succ d) k`), `A` and `A'`
   still both solve `isogenyEquation (pw p (succ d)) p D R S d P _ E` and remain `p^d`-divisible at
   degree `d`, yet even their mod-`p` projected `dividedParameter` coefficients at degree `d`
   **disagree** (`neg (entry (projectJet p I (succ d) Y') d ≐ entry (projectJet p I (succ d) Y) d)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector packet_scalar_cancel)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases eq_of_eqb)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_of_eq')

/-! ## Section 1: Final-Digit `P`-Kernel Perturbation and `isogenyEquation` Invariance -/

section IsogenyFinalDigitInvariance

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Perturbation `p^{k-1} •_{p^k} K` living in the top `p`-adic digit modulo `q = p^k`. -/
def finalDigitShift (p k D K : PTm n) : PTm n :=
  coeffScale (pw p k) D (pw p (pred k)) K
omit [Coefficients] [ModularCoefficients] in
ipra_subst finalDigitShift [subst_coeffScale, pw]

/-- Parameter code `⟨⟨q, D⟩, ⟨d, Δ⟩⟩` for `jetFinalRowDelta`. -/
def jetFinalRowData (q D d Δ : PTm n) : PTm n :=
  pairT (pairT q D) (pairT d Δ)
omit [Coefficients] [ModularCoefficients] in
ipra_subst jetFinalRowData

/-- `PTm 2` body returning `Δ` at row `d` and `coeffZero q D` elsewhere. -/
def jetFinalRowBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  sel (eqb (var 0) (fstT b)) (sndT b) (coeffZero (fstT a) (sndT a))

/-- Length-`succ d` jet supported exclusively at row `d` with value `Δ`. -/
def jetFinalRowDelta (q D d Δ : PTm n) : PTm n :=
  sequence jetFinalRowBody (succ d) (jetFinalRowData q D d Δ)
omit [Coefficients] [ModularCoefficients] in
ipra_subst jetFinalRowDelta [subst_sequence, subst_jetFinalRowData]

/-- Perturb the final row `d` of a length-`succ d` jet `A` by `Δ`. -/
def perturbJetFinalRow (q D d A Δ : PTm n) : PTm n :=
  jetAdd q D (succ d) A (jetFinalRowDelta q D d Δ)
omit [Coefficients] [ModularCoefficients] in
ipra_subst perturbJetFinalRow [subst_jetAdd, subst_jetFinalRowDelta]

omit [ModularCoefficients] in
private theorem jetFinalRowBody_at (q D d Δ i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetFinalRowBody i (jetFinalRowData q D d Δ) ≐
      sel (eqb i d) Δ (coeffZero q D) := by
  ipra_eval [jetFinalRowBody, jetFinalRowData, sel, eqb, subst_coeffZero]

omit [ModularCoefficients] in
theorem jetFinalRowDelta_lt (q D d Δ i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (jetFinalRowDelta q D d Δ) i ≐ coeffZero q D := by
  have hi_succ : Γ ⊢[PRAAx] lt i (succ d) := Common.lt_succ_of_le (le_of_lt hi)
  have heqb0 : Γ ⊢[PRAAx] eqb i d ≐ zero := by
    refine .orE (eqb_cases i d) Prf.hyp0 ?_
    exact .botE _ (lt_irrefl i _ (lt_congr (.eqRefl i) (eq_of_eqb Prf.hyp0).eqSymm hi.wk))
  exact (sequence_decode jetFinalRowBody hi_succ).eqTrans
    ((jetFinalRowBody_at q D d Δ i).eqTrans (sel_zero heqb0))

omit [ModularCoefficients] in
theorem jetFinalRowDelta_self (q D d Δ : PTm n) :
    Γ ⊢[PRAAx] entry (jetFinalRowDelta q D d Δ) d ≐ Δ := by
  have hd_succ : Γ ⊢[PRAAx] lt d (succ d) := Common.lt_succ_of_le (le_refl d)
  exact (sequence_decode jetFinalRowBody hd_succ).eqTrans
    ((jetFinalRowBody_at q D d Δ d).eqTrans (sel_one (eqb_of_eq (.eqRefl d))))

/-- Whenever `K · P = p • 1` modulo `q = p^k` (`k ≥ 1`), `P` annihilates `finalDigitShift p k D K`. -/
theorem final_digit_killed_by_P (p k D R S P K : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hD : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] le one k)
    (factor : Γ ⊢[PRAAx] coeffMul (pw p k) D R S K P ≐
      coeffScale (pw p k) D p (coeffUnit (pw p k) D R S)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffMul q D R S P (finalDigitShift p k D K) ≐ coeffZero q D := by
  intro q
  have hpow : Γ ⊢[PRAAx] pw p (pred k) * p ≐ q :=
    (pw_succ p (pred k)).eqSymm.eqTrans (congrAp2 powF (Common.pos_of_one_le hk).eqSymm (.eqRefl p))
  refine (coeff_scalar_right q D R S (pw p (pred k)) P K hq hD).eqTrans ?_
  refine (scalar_right_congr q D (pw p (pred k))
    ((coeff_mul_comm q D R S P K hq hD).eqTrans factor)).eqTrans ?_
  refine (scale_mul q D (pw p (pred k)) p _ hq).eqTrans ?_
  ipra_rw [hpow] using [subst_coeffScale]
  exact ModularCoefficients.coeff_scale_dvd q D q _ hq (dvd_self' (Common.pos_of_one_le hq))

/-- Positive powers `P^m` (`m ≥ 1`) also annihilate `finalDigitShift p k D K`. -/
theorem final_digit_killed_by_P_power (p k D R S P K m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one m)
    (factor : Γ ⊢[PRAAx] coeffMul (pw p k) D R S K P ≐
      coeffScale (pw p k) D p (coeffUnit (pw p k) D R S)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffMul q D R S (coeffPower q D R S P m) (finalDigitShift p k D K) ≐
      coeffZero q D := by
  intro q
  have pos := le_trans Common.one_le_two hq
  have hm_eq : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le hm
  have hPm1 : Γ ⊢[PRAAx] coeffPower q D R S P m ≐ coeffPower q D R S P (succ (pred m)) := by
    ipra_congr (coeffPower (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q, .eqRefl D, .eqRefl R, .eqRefl S, .eqRefl P, hm_eq]
  have hPm : Γ ⊢[PRAAx] coeffPower q D R S P m ≐
      coeffMul q D R S (coeffPower q D R S P (pred m)) P :=
    hPm1.eqTrans (coeff_power_succ q D R S P (pred m))
  exact (mul_pair_congr q D R S hPm (.eqRefl _)).eqTrans
    ((coeff_mul_assoc q D R S _ P _ hq hD hR).eqTrans
      ((mul_pair_congr q D R S (.eqRefl _)
        (final_digit_killed_by_P p k D R S P K pos hD hk factor)).eqTrans
        (empty_product q D R S _)))

omit [ModularCoefficients] in
private theorem coeff_add_zero_right_of_red (q F A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd q F A (coeffZero q F) ≐ A :=
  (add_comm_vec q F A (coeffZero q F)).eqTrans
    ((sum_congr q F (.eqRefl _) hA.eqSymm).eqTrans
      ((zero_scalar q F one A hq).eqTrans hA))

omit [ModularCoefficients] in
private theorem perturbJetFinalRow_lt (q D d A Δ i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hAi : Γ ⊢[PRAAx] coeffScale q D one (entry A i) ≐ entry A i)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (perturbJetFinalRow q D d A Δ) i ≐ entry A i :=
  (jet_add_at q D (succ d) A (jetFinalRowDelta q D d Δ) i (Common.lt_succ_of_le (le_of_lt hi))).eqTrans
    ((sum_congr q D (.eqRefl _) (jetFinalRowDelta_lt q D d Δ i hi)).eqTrans
      (coeff_add_zero_right_of_red q D (entry A i) hq hAi))

omit [ModularCoefficients] in
private theorem eval_jet_zero_eq (q F R S d N A B E : PTm n)
    (h0 : Γ ⊢[PRAAx] lt zero N)
    (same0 : Γ ⊢[PRAAx] entry A zero ≐ entry B zero) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N A E) zero ≐
      entry (evalJet q F R S d N B E) zero := by
  have hsame : Γ ⊢[PRAAx] sameThrough A B zero := by
    unfold sameThrough
    ipra_enter [hi] with [same0] using [subst_entry]
    have hz : _ ⊢[PRAAx] var 0 ≐ zero := (monus_zero (var 0)).eqSymm.eqTrans hi
    exact (entry_congr (.eqRefl _) hz).eqTrans (same0.eqTrans (entry_congr (.eqRefl _) hz.eqSymm))
  apply entry_sum_congr (taylorBody jetEntry) (taylorBody jetEntry) q F N (succ d)
    (taylorData q F R S N A E) (taylorData q F R S N B E) zero h0
  ipra_enter [_hm] with [h0, hsame] using [subst_taylorData, subst_sameThrough]
  ipra_scope m sh Δ_ctx shifting [q, F, R, S, N, A, B, E]
  have hAt : Δ_ctx ⊢[PRAAx] entry (inst2 (taylorBody jetEntry) m (taylorData q' F' R' S' N' A' E')) zero ≐
      coeffMul q' F' R' S' (entry E' m) (entry (jetPower q' F' R' S' N' A' m) zero) :=
    (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl zero)).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ h0).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) (.eqRefl _)))
  have hBt : Δ_ctx ⊢[PRAAx] entry (inst2 (taylorBody jetEntry) m (taylorData q' F' R' S' N' B' E')) zero ≐
      coeffMul q' F' R' S' (entry E' m) (entry (jetPower q' F' R' S' N' B' m) zero) :=
    (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl zero)).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ h0).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) (.eqRefl _)))
  have hp_same := jet_power_same_through q' F' R' S' N' A' B' zero m h0 hsame
  exact hAt.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl _)
    (same_through_at hp_same (le_refl zero))).eqTrans hBt.eqSymm)

omit [Coefficients] [ModularCoefficients] in
private theorem sameThrough_mono {A B i j : PTm n}
    (h : Γ ⊢[PRAAx] sameThrough A B j) (hij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] sameThrough A B i := by
  unfold sameThrough
  ipra_enter [hk] with [h, hij] using [subst_sameThrough, subst_entry]
  exact same_through_at h (le_trans hk hij)

omit [ModularCoefficients] in
private theorem eval_jet_next_prefix (q F R S d N A B E j : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one)
    (hE : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (hj : Γ ⊢[PRAAx] lt (succ j) N)
    (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (evalJet q F R S d N A E) (evalJet q F R S d N B E) (succ j) := by
  have h0N : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le (succ j)) hj
  have h0eq : Γ ⊢[PRAAx] entry (evalJet q F R S d N A E) zero ≐
      entry (evalJet q F R S d N B E) zero :=
    eval_jet_zero_eq q F R S d N A B E h0N (same_through_at same (zero_le j))
  unfold sameThrough
  ipra_enter [hi] with [hA, hE, hj, same, h0eq] using
    [subst_jetVanish, subst_sameThrough, subst_evalJet, subst_entry]
  ipra_scope i sh Δ_ctx shifting [q, F, R, S, d, N, A, B, E, j]
  ipra_cases (zero_or_succ i) as [hz, hs] with [hA, hE, hj, same, h0eq, hi]
  · exact (entry_congr (.eqRefl _) hz).eqTrans (h0eq.eqTrans (entry_congr (.eqRefl _) hz.eqSymm))
  · have hpi_le_j : (i ≐ succ (pred i)) :: Δ_ctx ⊢[PRAAx] le (pred i) j' :=
      Common.le_of_lt_succ (le_congr hs (.eqRefl (succ j')) hi)
    have hsame_pi := sameThrough_mono same hpi_le_j
    have hpi_lt_N : (i ≐ succ (pred i)) :: Δ_ctx ⊢[PRAAx] lt (succ (pred i)) N' :=
      lt_of_le_of_lt (Common.succ_le_succ hpi_le_j) hj
    have hnext := eval_jet_next q' F' R' S' d' N' A' B' E' (pred i) hA hE hpi_lt_N hsame_pi
    exact (entry_congr (.eqRefl _) hs).eqTrans (hnext.eqTrans (entry_congr (.eqRefl _) hs.eqSymm))

/-- **Invariance of `isogenyEquation` Under Final-Digit Perturbation (`tests/isogeny_parameter.py`
lines 78–89)**:
For `d ≥ 2` and `k ≥ 1`, perturbing the final row `A_d` of any solution `A` of
`isogenyEquation (pw p k) p D R S d P A E` by `finalDigitShift p k D K` preserves `isogenyEquation`
at cutoff `d` and preserves all entries through degree `pred d`. -/
theorem isogeny_equation_invariant_final_digit (p k D R S d P K A E : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hk : Γ ⊢[PRAAx] le one k) (hd2 : Γ ⊢[PRAAx] le two d)
    (factor : Γ ⊢[PRAAx] coeffMul (pw p k) D R S K P ≐
      coeffScale (pw p k) D p (coeffUnit (pw p k) D R S))
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p k) p D R S d P A E) :
    let q := pw p k
    let Δ := finalDigitShift p k D K
    let A' := perturbJetFinalRow q D d A Δ
    Γ ⊢[PRAAx]
      isogenyEquation q p D R S d P A' E ⋏
      sameThrough A A' (pred d) ⋏
      (entry A' d ≐ coeffAdd q D (entry A d) Δ) := by
  intro q Δ A'
  let N := succ d
  have pos := le_trans Common.one_le_two hq
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd2
  have hd_eq : Γ ⊢[PRAAx] succ (pred d) ≐ d := (Common.pos_of_one_le hd1).eqSymm
  have hd_lt_N : Γ ⊢[PRAAx] lt d N := Common.lt_succ_of_le (le_refl d)
  have hpred_lt_d : Γ ⊢[PRAAx] lt (pred d) d :=
    lt_congr (.eqRefl _) hd_eq (Common.lt_succ_of_le (le_refl (pred d)))
  have hΔ_red : Γ ⊢[PRAAx] coeffScale q D one Δ ≐ Δ :=
    (scale_mul q D one (pw p (pred k)) K pos).eqTrans
      (by ipra_rw [one_mul (pw p (pred k))] using [subst_coeffScale])
  have hsame : Γ ⊢[PRAAx] sameThrough A A' (pred d) := by
    unfold sameThrough
    dsimp only [A', Δ, q]
    ipra_enter [hi] with [pos, eq, hpred_lt_d] using
      [subst_entry, subst_perturbJetFinalRow, subst_finalDigitShift, subst_isogenyEquation, pw]
    ipra_scope i sh Δ_ctx shifting [p, k, D, R, S, d, P, K, A, E]
    have hi_d := lt_of_le_of_lt hi hpred_lt_d
    have hi_succ := Common.lt_succ_of_le (le_of_lt hi_d)
    have hAi_red := isogeny_normal (pw p' k') p' D' R' S' d' P' A' E' i eq hi_succ
    exact (perturbJetFinalRow_lt (pw p' k') D' d' A' (finalDigitShift p' k' D' K') i
      pos hAi_red hi_d).eqSymm
  have hA'_d : Γ ⊢[PRAAx] entry A' d ≐ coeffAdd q D (entry A d) Δ :=
    (jet_add_at q D N A _ d hd_lt_N).eqTrans
      (sum_congr q D (.eqRefl _) (jetFinalRowDelta_self q D d Δ))
  have hc1 : Γ ⊢[PRAAx] jetScale q D N one A' ≐ A' := by
    dsimp only [A', Δ, q, N] at hΔ_red ⊢
    refine sequence_congr_bounded jetScaleBody jetAddBody (succ d) _ _ ?_
    ipra_enter [hi] with [pos, eq, hΔ_red] using
      [subst_jetScaleData, subst_jetAddData, subst_perturbJetFinalRow, subst_jetFinalRowDelta,
       subst_finalDigitShift, subst_isogenyEquation, subst_coeffScale, pw]
    ipra_scope i sh Δ_ctx shifting [p, k, D, R, S, d, P, K, A, E]
    let q' := pw p' k'
    let Δ' := finalDigitShift p' k' D' K'
    have hAi_red := isogeny_normal q' p' D' R' S' d' P' A' E' i eq hi
    have hEi_red : Δ_ctx ⊢[PRAAx] coeffScale q' D' one (entry (jetFinalRowDelta q' D' d' Δ') i) ≐
        entry (jetFinalRowDelta q' D' d' Δ') i := by
      ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hi)) as [hlt, heq] with [hΔ_red]
      · have hz := jetFinalRowDelta_lt q' D' d' Δ' i hlt
        exact (scalar_right_congr q' D' one hz).eqTrans ((scalar_zero_vec q' D' one).eqTrans hz.eqSymm)
      · have hs := (entry_congr (.eqRefl _) heq).eqTrans (jetFinalRowDelta_self q' D' d' Δ')
        exact (scalar_right_congr q' D' one hs).eqTrans (hΔ_red.eqTrans hs.eqSymm)
    exact (jet_scale_body q' D' one _ i).eqTrans
      ((scalar_right_congr q' D' one (jet_add_at q' D' (succ d') A' _ i hi)).eqTrans
        ((scalar_sum_vec q' D' one _ _ pos).eqTrans
          ((sum_congr q' D' hAi_red hEi_red).eqTrans
            (jet_add_body q' D' A' _ i).eqSymm)))
  have hc2 : Γ ⊢[PRAAx] jetVanish q D N A' one := by
    unfold jetVanish
    dsimp only [A', Δ, q, N]
    ipra_enter [hiN, hi1] with [pos, hd1, eq] using
      [subst_entry, subst_coeffZero, subst_perturbJetFinalRow, subst_finalDigitShift,
       subst_isogenyEquation, pw]
    ipra_scope i sh Δ_ctx shifting [p, k, D, R, S, d, P, K, A, E]
    have hi_d := lt_of_lt_of_le hi1 hd1
    have hAi_red := isogeny_normal (pw p' k') p' D' R' S' d' P' A' E' i eq hiN
    exact (perturbJetFinalRow_lt (pw p' k') D' d' A' (finalDigitShift p' k' D' K') i
      pos hAi_red hi_d).eqTrans (jet_vanish_at _ _ _ A' one i eq.andE₂.andE₁ hiN hi1)
  have hc3 : Γ ⊢[PRAAx] entry A' one ≐ coeffScale q D p (coeffUnit q D R S) := by
    have h1_lt_N : Γ ⊢[PRAAx] lt one N := Common.lt_succ_of_le (le_of_lt hd2)
    have hA1_red := isogeny_normal q p D R S d P A E one eq h1_lt_N
    exact (perturbJetFinalRow_lt q D d A Δ one pos hA1_red hd2).eqTrans eq.andE₂.andE₂.andE₁
  have hc4 : Γ ⊢[PRAAx] jetVanish q D N E two := eq.andE₂.andE₂.andE₂.andE₁
  have heval_same : Γ ⊢[PRAAx]
      sameThrough (evalJet q D R S d N A E) (evalJet q D R S d N A' E) d := by
    have h0 := eval_jet_next_prefix q D R S d N A A' E (pred d)
      eq.andE₂.andE₁ hc4 (lt_congr hd_eq.eqSymm (.eqRefl N) hd_lt_N) hsame
    unfold sameThrough
    dsimp only [A', Δ, q, N] at h0 ⊢
    ipra_enter [hi] with [h0, hd_eq] using
      [subst_sameThrough, subst_entry, subst_evalJet, subst_perturbJetFinalRow,
       subst_finalDigitShift, pw]
    exact same_through_at h0 (le_congr (.eqRefl _) hd_eq.eqSymm hi)
  have hc5 : Γ ⊢[PRAAx] jetAct q D R S N P A' ≐
      jetAdd q D N (jetAct q D R S N P (evalJet q D R S d N A' E)) (jetRescale q D R S N P A') := by
    have hkill1 := final_digit_killed_by_P p k D R S P K pos hD hk factor
    have hkilld := final_digit_killed_by_P_power p k D R S P K d hq hD hR hk hd1 factor
    dsimp only [A', Δ, q, N] at heval_same hA'_d hkill1 hkilld ⊢
    refine sequence_congr_bounded jetActBody jetAddBody (succ d) _ _ ?_
    ipra_enter [hj] with [pos, eq, hA'_d, heval_same, hkill1, hkilld] using
      [subst_jetActData, subst_jetAddData, subst_jetAct, subst_evalJet, subst_jetRescale,
       subst_perturbJetFinalRow, subst_finalDigitShift, subst_isogenyEquation,
       subst_sameThrough, subst_entry, subst_coeffAdd, subst_coeffMul, subst_coeffPower,
       subst_coeffZero, pw]
    ipra_scope j sh Δ_ctx shifting [p, k, D, R, S, d, P, K, A, E]
    let q' := pw p' k'
    let N' := succ d'
    let Δ' := finalDigitShift p' k' D' K'
    let A'' := perturbJetFinalRow q' D' d' A' Δ'
    have hj_le_d : Δ_ctx ⊢[PRAAx] le j d' := Common.le_of_lt_succ hj
    have hev_j : Δ_ctx ⊢[PRAAx] entry (evalJet q' D' R' S' d' N' A'' E') j ≐
        entry (evalJet q' D' R' S' d' N' A' E') j :=
      (same_through_at heval_same hj_le_d).eqSymm
    have hrow_A := isogeny_at q' p' D' R' S' d' P' A' E' j eq hj
    have hAj_red := isogeny_normal q' p' D' R' S' d' P' A' E' j eq hj
    have hPA''_j : Δ_ctx ⊢[PRAAx] coeffMul q' D' R' S' P' (entry A'' j) ≐
        coeffMul q' D' R' S' P' (entry A' j) := by
      ipra_cases (lt_or_eq_of_le hj_le_d) as [hlt, heq_jd] with [pos, hAj_red, hA'_d, hkill1]
      · exact mul_pair_congr q' D' R' S' (.eqRefl P')
          (perturbJetFinalRow_lt q' D' d' A' Δ' j pos hAj_red hlt)
      · have hent : _ ⊢[PRAAx] entry A'' j ≐ coeffAdd q' D' (entry A' d') Δ' :=
          (entry_congr (.eqRefl A'') heq_jd).eqTrans hA'_d
        have hAd : _ ⊢[PRAAx] entry A' d' ≐ entry A' j := entry_congr (.eqRefl A') heq_jd.eqSymm
        exact (mul_pair_congr q' D' R' S' (.eqRefl P') hent).eqTrans
          ((mul_add_vec q' D' R' S' P' _ _ pos).eqTrans
            ((sum_congr q' D' (mul_pair_congr q' D' R' S' (.eqRefl P') hAd) hkill1).eqTrans
              ((add_comm_vec q' D' _ _).eqTrans (zero_add_product q' D' R' S' P' (entry A' j) pos))))
    have hPdA''_j : Δ_ctx ⊢[PRAAx] coeffMul q' D' R' S' (coeffPower q' D' R' S' P' j) (entry A'' j) ≐
        coeffMul q' D' R' S' (coeffPower q' D' R' S' P' j) (entry A' j) := by
      ipra_cases (lt_or_eq_of_le hj_le_d) as [hlt, heq_jd] with [pos, hAj_red, hA'_d, hkilld]
      · exact mul_pair_congr q' D' R' S' (.eqRefl _)
          (perturbJetFinalRow_lt q' D' d' A' Δ' j pos hAj_red hlt)
      · have hent : _ ⊢[PRAAx] entry A'' j ≐ coeffAdd q' D' (entry A' d') Δ' :=
          (entry_congr (.eqRefl A'') heq_jd).eqTrans hA'_d
        have hAd : _ ⊢[PRAAx] entry A' d' ≐ entry A' j := entry_congr (.eqRefl A') heq_jd.eqSymm
        have hkillj : _ ⊢[PRAAx] coeffMul q' D' R' S' (coeffPower q' D' R' S' P' j) Δ' ≐
            coeffZero q' D' :=
          (mul_pair_congr q' D' R' S'
            (by ipra_rw [heq_jd] using [subst_coeffPower]) (.eqRefl Δ')).eqTrans hkilld
        exact (mul_pair_congr q' D' R' S' (.eqRefl _) hent).eqTrans
          ((mul_add_vec q' D' R' S' _ _ _ pos).eqTrans
            ((sum_congr q' D' (mul_pair_congr q' D' R' S' (.eqRefl _) hAd) hkillj).eqTrans
              ((add_comm_vec q' D' _ _).eqTrans
                (zero_add_product q' D' R' S' _ (entry A' j) pos))))
    have hlhs : Δ_ctx ⊢[PRAAx] inst2 jetActBody j (jetActData q' D' R' S' P' A'') ≐
        coeffMul q' D' R' S' P' (entry A' j) :=
      (jet_act_body q' D' R' S' P' A'' j).eqTrans hPA''_j
    have hrhs : Δ_ctx ⊢[PRAAx] inst2 jetAddBody j
        (jetAddData q' D' (jetAct q' D' R' S' N' P' (evalJet q' D' R' S' d' N' A'' E'))
          (jetRescale q' D' R' S' N' P' A'')) ≐
        coeffAdd q' D' (coeffMul q' D' R' S' P' (entry (evalJet q' D' R' S' d' N' A' E') j))
          (coeffMul q' D' R' S' (coeffPower q' D' R' S' P' j) (entry A' j)) :=
      (jet_add_body q' D' _ _ j).eqTrans
        (sum_congr q' D'
          ((jet_act_at q' D' R' S' N' P' _ j hj).eqTrans
            (mul_pair_congr q' D' R' S' (.eqRefl P') hev_j))
          ((jet_rescale_at q' D' R' S' N' P' A'' j hj).eqTrans hPdA''_j))
    exact hlhs.eqTrans (hrow_A.eqTrans hrhs.eqSymm)
  exact .andI (.andI hc1 (.andI hc2 (.andI hc3 (.andI hc4 hc5)))) (.andI hsame hA'_d)

end IsogenyFinalDigitInvariance

/-! ## Section 2: Exact `1`-Digit Precision Loss and Sharpness of `lt (succ d) k` -/

section IsogenyPrecisionSharpness

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] in
private theorem scalar_zero_proj (p q D I : PTm n) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffZero q D) ≐ coeffZero p I := by
  have hz : Γ ⊢[PRAAx] coeffZero q D ≐
      HeckeColengthResidueSums.scalarVector q D zero (coeffZero q D) := by
    have h0 : Γ ⊢[PRAAx] coeffScale q D zero (coeffZero q D) ≐ coeffZero q D :=
      scalar_zero_vec q D zero
    rw [coordinate_scale] at h0
    exact h0.eqSymm
  have h1 : Γ ⊢[PRAAx] scalarVector p I one (coeffZero q D) ≐
      scalarVector p I zero (coeffZero p I) := by
    refine packed_vectors_eq_of_entries I _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hl] with [hI, hz] using
      [subst_scalarVector, HeckeColengthResidueSums.subst_scalarVector, subst_coeffZero, subst_entry]
    ipra_scope l sh Δ_ctx shifting [p, q, D, I]
    have hlD := lt_of_lt_of_le hl hI
    have hze : Δ_ctx ⊢[PRAAx] entry (coeffZero q' D') l ≐ zero :=
      (entry_congr hz (.eqRefl l)).eqTrans
        ((HeckeColengthResidueSums.scalar_vector_at q' D' zero (coeffZero q' D') l hlD).eqTrans
          ((congrAp2 remF (zero_mul _) (.eqRefl q')).eqTrans (rem_zero q')))
    exact (scalar_vector_at p' I' one (coeffZero q' D') l hl).eqTrans
      ((congrAp2 remF ((one_mul _).eqTrans hze) (.eqRefl p')).eqTrans
        ((congrAp2 remF (zero_mul (entry (coeffZero p' I') l)).eqSymm (.eqRefl p')).eqTrans
          (scalar_vector_at p' I' zero (coeffZero p' I') l hl).eqSymm))
  have h2 : Γ ⊢[PRAAx] scalarVector p I zero (coeffZero p I) ≐ coeffZero p I := by
    rw [← coordinate_scale]
    exact scalar_zero_vec p I zero
  exact h1.eqTrans h2

omit [MonicCoefficients] in
/-- Whenever `scalarVector p I one K ≠ 0` (`I ≤ D`, `k ≥ 1`, `p` prime), `finalDigitShift p k D K`
is nonzero modulo `q = p^k`, and adding it to any reduced vector `V` yields a strictly distinct
vector. -/
theorem final_digit_shift_ne_zero (p k D I K V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hI : Γ ⊢[PRAAx] le I D)
    (hV_red : Γ ⊢[PRAAx] coeffScale (pw p k) D one V ≐ V)
    (hK_nz : Γ ⊢[PRAAx] neg (scalarVector p I one K ≐ coeffZero p I)) :
    let q := pw p k
    let Δ := finalDigitShift p k D K
    Γ ⊢[PRAAx]
      neg (Δ ≐ coeffZero q D) ⋏
      neg (coeffAdd q D V Δ ≐ V) := by
  intro q Δ
  have posp := le_trans Common.one_le_two hp.andE₁
  have posq := pw_one_le posp k
  have hc_pos := pw_one_le posp (pred k)
  have hk_eq : Γ ⊢[PRAAx] succ (pred k) ≐ k := (Common.pos_of_one_le hk).eqSymm
  have hlt_pk : Γ ⊢[PRAAx] lt (pred k) k :=
    lt_congr (.eqRefl _) hk_eq (Common.lt_succ_of_le (le_refl (pred k)))
  have hsmall := pw_lt_exp hp.andE₁ hlt_pk
  have hne0 : Γ ⊢[PRAAx] neg (Δ ≐ coeffZero q D) := by
    refine .impI ?_
    let Δ_ctx : List (Fm PTm n) := (Δ ≐ coeffZero q D) :: Γ
    have heq_sc : Δ_ctx ⊢[PRAAx]
        HeckeColengthResidueSums.scalarVector q D (pw p (pred k)) K ≐
        HeckeColengthResidueSums.scalarVector q D (pw p (pred k)) (coeffZero q D) := by
      have hL : Δ_ctx ⊢[PRAAx] coeffScale q D (pw p (pred k)) K ≐
          coeffScale q D (pw p (pred k)) (coeffZero q D) :=
        Prf.hyp0.eqTrans (scalar_zero_vec q D (pw p (pred k))).eqSymm
      rw [coordinate_scale, coordinate_scale] at hL
      exact hL
    have hcan := packet_scalar_cancel p k D I (pw p (pred k)) K (coeffZero q D)
      hp.wk hc_pos.wk hsmall.wk hI.wk heq_sc
    exact hK_nz.wk.impE (hcan.eqTrans (scalar_zero_proj p q D I hI.wk))
  have hne_add : Γ ⊢[PRAAx] neg (coeffAdd q D V Δ ≐ V) := by
    refine .impI ?_
    let Δ_ctx : List (Fm PTm n) := (coeffAdd q D V Δ ≐ V) :: Γ
    have h1q : Δ_ctx ⊢[PRAAx] pred q + one ≐ q :=
      (by ipra_ring : Δ_ctx ⊢[PRAAx] pred q + one ≐ succ (pred q)).eqTrans
        (Common.pos_of_one_le posq.wk).eqSymm
    have hnegV : Δ_ctx ⊢[PRAAx] coeffAdd q D (coeffScale q D (pred q) V) V ≐ coeffZero q D := by
      refine (sum_congr q D (.eqRefl _) hV_red.wk.eqSymm).eqTrans ?_
      refine (scalar_add_vec q D (pred q) one V posq.wk).eqSymm.eqTrans ?_
      ipra_rw [h1q] using [subst_coeffScale]
      exact ModularCoefficients.coeff_scale_dvd q D q V posq.wk (dvd_self' (Common.pos_of_one_le posq.wk))
    have hΔ0 : Δ_ctx ⊢[PRAAx] Δ ≐ coeffZero q D :=
      (zero_scalar q D (pw p (pred k)) K posq.wk).eqSymm.eqTrans
        ((sum_congr q D hnegV.eqSymm (.eqRefl Δ)).eqTrans
          ((add_assoc_vec q D _ V Δ posq.wk).eqTrans
            ((sum_congr q D (.eqRefl _) Prf.hyp0).eqTrans hnegV)))
    exact hne0.wk.impE hΔ0
  exact .andI hne0 hne_add

/-- **Exact `1`-Digit Precision Loss on `dividedParameter` (`tests/isogeny_parameter.py`
lines 78–91)**:
At double precision `q = p^{2d}` (`d ≥ 2`) under `isogenyReduction` with
`scalarVector p I one K ≠ 0`:
1. Both `A` and `A' = perturbJetFinalRow q D d A (finalDigitShift p (d+d) D K)` satisfy
   `isogenyEquation q p D R S d P _ E` and equal the `p`-dilations of
   `Y = dividedParameter q p D d A` and `Y' = dividedParameter q p D d A'`;
2. `Y'` and `Y` **differ** at degree `d` (`neg (entry Y' d ≐ entry Y d)`), recording the
   unavoidable `1`-digit precision loss from multiplication by `P`;
3. Yet their mod-`p` projections **agree** across all degrees `0 ≤ j ≤ d`
   (`projectJet p I (succ d) Y' ≐ projectJet p I (succ d) Y`). -/
theorem isogeny_divided_parameter_precision_loss (p d D I R S r s P K t A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd2 : Γ ⊢[PRAAx] le two d)
    (red : Γ ⊢[PRAAx] isogenyReduction (pw p (d + d)) p D I R S r s P K t)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d + d)) p D R S d P A E)
    (hK_nz : Γ ⊢[PRAAx] neg (scalarVector p I one K ≐ coeffZero p I)) :
    let q := pw p (d + d)
    let Δ := finalDigitShift p (d + d) D K
    let A' := perturbJetFinalRow q D d A Δ
    let Y := dividedParameter q p D d A
    let Y' := dividedParameter q p D d A'
    Γ ⊢[PRAAx]
      isogenyEquation q p D R S d P A' E ⋏
      (A ≐ jetDilation q D (succ d) p Y) ⋏
      (A' ≐ jetDilation q D (succ d) p Y') ⋏
      neg (entry Y' d ≐ entry Y d) ⋏
      (projectJet p I (succ d) Y' ≐ projectJet p I (succ d) Y) := by
  intro q Δ A' Y Y'
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd2
  have hk1 : Γ ⊢[PRAAx] le one (d + d) := le_trans hd1 (le_add_right d d)
  have hq := red.andE₁
  have hD := red.andE₂.andE₁
  have hR := red.andE₂.andE₂.andE₁
  have hI := red.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hfactor := red.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hd_lt : Γ ⊢[PRAAx] lt d (succ d) := Common.lt_succ_of_le (le_refl d)
  have hinv := isogeny_equation_invariant_final_digit p (d + d) D R S d P K A E
    hq hD hR hk1 hd2 hfactor eq
  have eq' := hinv.andE₁
  have hsame_A := hinv.andE₂.andE₁
  have hA'_d := hinv.andE₂.andE₂
  have hdil_A := isogeny_dilation_of_reduction p d D I R S r s P K t A E hp red eq
  have hdil_A' := isogeny_dilation_of_reduction p d D I R S r s P K t A' E hp red eq'
  have hAd_red := isogeny_normal q p D R S d P A E d eq hd_lt
  have hA'_ne_A : Γ ⊢[PRAAx] neg (entry A' d ≐ entry A d) :=
    .impI ((final_digit_shift_ne_zero p (d + d) D I K (entry A d)
      hp hk1 hI hAd_red hK_nz).andE₂.wk.impE (hA'_d.wk.eqSymm.eqTrans Prf.hyp0))
  have hY'_ne_Y : Γ ⊢[PRAAx] neg (entry Y' d ≐ entry Y d) := by
    refine .impI ?_
    let Δ_ctx : List (Fm PTm n) := (entry Y' d ≐ entry Y d) :: Γ
    have hAd_eq : Δ_ctx ⊢[PRAAx] entry A' d ≐ entry A d :=
      (entry_congr hdil_A'.wk (.eqRefl d)).eqTrans
        ((jet_dilation_at q D (succ d) p Y' d hd_lt.wk).eqTrans
          ((scalar_right_congr q D (pw p d) Prf.hyp0).eqTrans
            ((jet_dilation_at q D (succ d) p Y d hd_lt.wk).eqSymm.eqTrans
              (entry_congr hdil_A.wk.eqSymm (.eqRefl d)))))
    exact hA'_ne_A.wk.impE hAd_eq
  -- Mod-p projection agreement across all j < succ d
  have hd_eq : Γ ⊢[PRAAx] succ (pred d) ≐ d := (Common.pos_of_one_le hd1).eqSymm
  have hpred1 : Γ ⊢[PRAAx] le one (pred d) :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) hd_eq.eqSymm hd2)
  have hpred_lt_d : Γ ⊢[PRAAx] lt (pred d) d :=
    lt_congr (.eqRefl _) hd_eq (Common.lt_succ_of_le (le_refl (pred d)))
  have hsame_Y : Γ ⊢[PRAAx] sameThrough Y Y' (pred d) := by
    unfold sameThrough
    dsimp only [Y, Y', A', Δ, q] at hsame_A ⊢
    ipra_enter [hi] with [hpred_lt_d, hsame_A] using
      [subst_sameThrough, subst_entry, subst_dividedParameter, subst_perturbJetFinalRow,
       subst_finalDigitShift, pw]
    have hi_succ := Common.lt_succ_of_le (le_of_lt (lt_of_le_of_lt hi hpred_lt_d))
    exact (divided_parameter_at _ _ _ _ _ _ hi_succ).eqTrans
      ((scalar_right_congr _ _ one
        (by ipra_rw [same_through_at hsame_A hi] using [FiniteAlgebra.subst_quotientVector])).eqTrans
        (divided_parameter_at _ _ _ _ _ _ hi_succ).eqSymm)
  have hY_van : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one := by
    unfold jetVanish
    dsimp only [Y, q]
    ipra_enter [hi_succ, hi1] with [eq] using
      [subst_entry, subst_dividedParameter, subst_coeffZero, subst_isogenyEquation, pw]
    ipra_scope i sh Δ_ctx shifting [p, d, D]
    let A_s := sh A
    have hA0 : Δ_ctx ⊢[PRAAx] entry A_s i ≐ coeffZero (pw p' (d' + d')) D' :=
      jet_vanish_at _ _ _ _ _ i eq.andE₂.andE₁ hi_succ hi1
    have hpw0 : Δ_ctx ⊢[PRAAx] pw p' i ≐ one :=
      (congrAp2 powF ((monus_zero i).eqSymm.eqTrans (Common.le_of_lt_succ hi1))
        (.eqRefl p')).eqTrans (pw_zero p')
    have hq0 : Δ_ctx ⊢[PRAAx] quotientVector (pw p' i) D' (entry A_s i) ≐
        quotientVector one D' (coeffZero (pw p' (d' + d')) D') := by
      ipra_congr (quotientVector (var 0) (var 1) (var 2) : PTm 3)
        with [hpw0, .eqRefl D', hA0] using [FiniteAlgebra.subst_quotientVector]
    have hzero_q : Δ_ctx ⊢[PRAAx] coeffScale (pw p' (d' + d')) D' one
        (quotientVector one D' (coeffZero (pw p' (d' + d')) D')) ≐
        coeffZero (pw p' (d' + d')) D' := by
      refine exact_quotient (pw p' (d' + d')) D' one
        (coeffZero (pw p' (d' + d')) D') (le_refl one)
        (scalar_zero_vec (pw p' (d' + d')) D' one) ?_
      ipra_enter [_hl] using [subst_coeffZero, subst_entry]
      exact dvd_of_eq (d' := zero) (w := _) (one_mul _).eqSymm
    exact (divided_parameter_at _ _ _ _ _ _ hi_succ).eqTrans
      ((scalar_right_congr _ _ one hq0).eqTrans hzero_q)
  have prior_A : Γ ⊢[PRAAx] sameThrough A (jetDilation q D (succ d) p Y) (pred d) := by
    unfold sameThrough
    dsimp only [Y, q] at hdil_A ⊢
    ipra_enter [_hi] with [hdil_A] using [subst_entry, subst_jetDilation, subst_dividedParameter, pw]
    exact entry_congr hdil_A (.eqRefl (var 0))
  have prior_A' : Γ ⊢[PRAAx] sameThrough A' (jetDilation q D (succ d) p Y') (pred d) := by
    unfold sameThrough
    dsimp only [Y', A', Δ, q] at hdil_A' ⊢
    ipra_enter [_hi] with [hdil_A'] using
      [subst_entry, subst_jetDilation, subst_dividedParameter, subst_perturbJetFinalRow,
       subst_finalDigitShift, pw]
    exact entry_congr hdil_A' (.eqRefl (var 0))
  have hstep_A := (isogeny_step_of_reduction p d D I R S r s P K t A E (pred d)
    hp red eq hpred1 hpred_lt_d prior_A).andE₂
  have hstep_A' := (isogeny_step_of_reduction p d D I R S r s P K t A' E (pred d)
    hp red eq' hpred1 hpred_lt_d prior_A').andE₂
  have hspd_lt : Γ ⊢[PRAAx] lt (succ (pred d)) (succ d) :=
    lt_congr hd_eq.eqSymm (.eqRefl (succ d)) hd_lt
  have hev_Y_d : Γ ⊢[PRAAx] entry (evalJet q D R S d (succ d) Y E) (succ (pred d)) ≐
      entry (evalJet q D R S d (succ d) Y' E) (succ (pred d)) :=
    eval_jet_next q D R S d (succ d) Y Y' E (pred d) hY_van eq.andE₂.andE₂.andE₂.andE₁
      hspd_lt hsame_Y
  have hproj_d : Γ ⊢[PRAAx]
      entry (projectJet p I (succ d) Y') d ≐ entry (projectJet p I (succ d) Y) d := by
    have hL := (entry_congr (.eqRefl (projectJet p I (succ d) Y')) hd_eq.eqSymm).eqTrans hstep_A'
    have hR_p := (entry_congr (.eqRefl (projectJet p I (succ d) Y)) hd_eq.eqSymm).eqTrans hstep_A
    have hsc_ev : Γ ⊢[PRAAx]
        scalarVector p I one (entry (evalJet q D R S d (succ d) Y' E) (succ (pred d))) ≐
        scalarVector p I one (entry (evalJet q D R S d (succ d) Y E) (succ (pred d))) := by
      ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl p, .eqRefl I, .eqRefl one, hev_Y_d.eqSymm] using [subst_scalarVector]
    have hmid : Γ ⊢[PRAAx]
        entry (projectJet p I (succ d) (evalJet q D R S d (succ d) Y' E)) (succ (pred d)) ≐
        entry (projectJet p I (succ d) (evalJet q D R S d (succ d) Y E)) (succ (pred d)) :=
      (project_jet_at p I (succ d) _ (succ (pred d)) hspd_lt).eqTrans
        (hsc_ev.eqTrans (project_jet_at p I (succ d) _ (succ (pred d)) hspd_lt).eqSymm)
    exact hL.eqTrans (hmid.eqTrans hR_p.eqSymm)
  have hproj_eq : Γ ⊢[PRAAx] projectJet p I (succ d) Y' ≐ projectJet p I (succ d) Y := by
    dsimp only [Y, Y', A', Δ, q] at hsame_Y hproj_d ⊢
    refine sequence_eq_of_entries _ _ (succ d) _ _ ?_
    ipra_enter [hj] with [hsame_Y, hproj_d, hpred_lt_d, hd_eq] using
      [subst_sameThrough, subst_entry, subst_projectJet, subst_dividedParameter,
       subst_perturbJetFinalRow, subst_finalDigitShift, pw]
    ipra_scope j sh Δ_ctx shifting [p, d, D, I, K]
    let A_s := sh A
    have hj_le_d : Δ_ctx ⊢[PRAAx] le j d' := Common.le_of_lt_succ hj
    ipra_cases (lt_or_eq_of_le hj_le_d) as [hlt, heq_jd] with [hsame_Y, hproj_d, hd_eq, hj]
    · have hj_le_pred : lt j d' :: Δ_ctx ⊢[PRAAx] le j (pred d') :=
        Common.le_of_lt_succ (lt_congr (.eqRefl j) hd_eq.eqSymm hlt)
      have hYj : lt j d' :: Δ_ctx ⊢[PRAAx]
          entry (dividedParameter (pw p' (d' + d')) p' D' d'
            (perturbJetFinalRow (pw p' (d' + d')) D' d' A_s
              (finalDigitShift p' (d' + d') D' K'))) j ≐
          entry (dividedParameter (pw p' (d' + d')) p' D' d' A_s) j :=
        (same_through_at hsame_Y hj_le_pred).eqSymm
      have hsc_j : lt j d' :: Δ_ctx ⊢[PRAAx]
          scalarVector p' I' one
            (entry (dividedParameter (pw p' (d' + d')) p' D' d'
              (perturbJetFinalRow (pw p' (d' + d')) D' d' A_s
                (finalDigitShift p' (d' + d') D' K'))) j) ≐
          scalarVector p' I' one
            (entry (dividedParameter (pw p' (d' + d')) p' D' d' A_s) j) := by
        ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl p', .eqRefl I', .eqRefl one, hYj] using [subst_scalarVector]
      exact (project_jet_at p' I' (succ d') _ j hj).eqTrans
        (hsc_j.eqTrans (project_jet_at p' I' (succ d') _ j hj).eqSymm)
    · exact (entry_congr (.eqRefl _) heq_jd).eqTrans
        (hproj_d.eqTrans (entry_congr (.eqRefl _) heq_jd.eqSymm))
  exact .andI eq' (.andI hdil_A (.andI hdil_A' (.andI hY'_ne_Y hproj_eq)))

omit [ModularCoefficients] [MonicCoefficients] in
private theorem project_add_mod_p (p q D I A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffAdd q D A B) ≐
      coeffAdd p I (scalarVector p I one A) (scalarVector p I one B) := by
  rw [coordinate_add, coordinate_add]
  exact LeanProofs.IPRA.Algebra.FiniteAlgebra.project_sum p q D I A B hp hq hd hI

omit [MonicCoefficients] in
/-- **Sharpness of the `lt (succ d) k` Precision Bound (`k = succ d`, `tests/isogeny_parameter.py`
`test_cancellation_needs_room` lines 110–120)**:
At `q = p^{d+1}` (`k = succ d`, one `p`-adic digit fewer than `lt (succ d) k`), `A'` still solves
`isogenyEquation q p D R S d P A' E` and its degree-`d` row remains divisible by `p^d`, YET when
`scalarVector p I one K ≠ 0`, the mod-`p` projected `dividedParameter` coefficients of `A` and `A'`
at degree `d` **disagree**. -/
theorem isogeny_precision_bound_sharp (p d D I R S P K A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd2 : Γ ⊢[PRAAx] le two d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (succ d)) D))
    (hI : Γ ⊢[PRAAx] le I D)
    (factor : Γ ⊢[PRAAx] coeffMul (pw p (succ d)) D R S K P ≐
      coeffScale (pw p (succ d)) D p (coeffUnit (pw p (succ d)) D R S))
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (succ d)) p D R S d P A E)
    (hdiv : Γ ⊢[PRAAx] vectorMultiple D (pw p d) (entry A d))
    (hK_nz : Γ ⊢[PRAAx] neg (scalarVector p I one K ≐ coeffZero p I)) :
    let q := pw p (succ d)
    let Δ := finalDigitShift p (succ d) D K
    let A' := perturbJetFinalRow q D d A Δ
    let Y := dividedParameter q p D d A
    let Y' := dividedParameter q p D d A'
    Γ ⊢[PRAAx]
      isogenyEquation q p D R S d P A' E ⋏
      vectorMultiple D (pw p d) (entry A' d) ⋏
      neg (entry (projectJet p I (succ d) Y') d ≐ entry (projectJet p I (succ d) Y) d) := by
  intro q Δ A' Y Y'
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hk1 : Γ ⊢[PRAAx] le one (succ d) := Common.one_le_succ d
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk1)
  have posq := le_trans Common.one_le_two hq
  have hd_dvd : Γ ⊢[PRAAx] dvd p q :=
    dvd_of_eq' (Common.pos_of_one_le posp) ((pw_succ p d).eqTrans (mul_comm _ _))
  have hd_lt : Γ ⊢[PRAAx] lt d (succ d) := Common.lt_succ_of_le (le_refl d)
  have hinv := isogeny_equation_invariant_final_digit p (succ d) D R S d P K A E
    hq hD hR hk1 hd2 factor eq
  have eq' := hinv.andE₁
  have hA'_d := hinv.andE₂.andE₂
  have hΔ_eq : Γ ⊢[PRAAx] Δ ≐ coeffScale q D (pw p d) K := by
    dsimp only [Δ, finalDigitShift, q]
    ipra_rw [pred_succ d] using [subst_coeffScale, pw]
  let Q_A := quotientVector (pw p d) D (entry A d)
  have hAd_red := isogeny_normal q p D R S d P A E d eq hd_lt
  have hAd_ex : Γ ⊢[PRAAx] coeffScale q D (pw p d) Q_A ≐ entry A d :=
    exact_quotient q D (pw p d) (entry A d) (pw_one_le posp d) hAd_red hdiv
  have hA'd_sc : Γ ⊢[PRAAx] entry A' d ≐ coeffScale q D (pw p d) (coeffAdd q D Q_A K) :=
    hA'_d.eqTrans ((sum_congr q D hAd_ex.eqSymm hΔ_eq).eqTrans
      (scalar_sum_vec q D (pw p d) Q_A K posq).eqSymm)
  have hdiv' : Γ ⊢[PRAAx] vectorMultiple D (pw p d) (entry A' d) := by
    have hvm := vector_multiple_power p (succ d) D d (coeffAdd q D Q_A K) posp (le_succ_self d)
    ipra_rw [hA'd_sc] using [subst_vectorMultiple]
    exact hvm
  let Q_A' := quotientVector (pw p d) D (entry A' d)
  have hA'd_red := isogeny_normal q p D R S d P A' E d eq' hd_lt
  have hA'd_ex : Γ ⊢[PRAAx] coeffScale q D (pw p d) Q_A' ≐
      coeffScale q D (pw p d) (coeffAdd q D Q_A K) :=
    (exact_quotient q D (pw p d) (entry A' d) (pw_one_le posp d) hA'd_red hdiv').eqTrans hA'd_sc
  have hsmall := pw_lt_exp h2p hd_lt
  have hcan : Γ ⊢[PRAAx] scalarVector p I one Q_A' ≐
      scalarVector p I one (coeffAdd q D Q_A K) := by
    have hsc := hA'd_ex
    rw [coordinate_scale, coordinate_scale] at hsc
    exact packet_scalar_cancel p (succ d) D I (pw p d) Q_A' (coeffAdd q D Q_A K)
      hp (pw_one_le posp d) hsmall hI hsc
  have hproj_shift : Γ ⊢[PRAAx] entry (projectJet p I (succ d) Y') d ≐
      coeffAdd p I (entry (projectJet p I (succ d) Y) d) (scalarVector p I one K) :=
    (project_divided_at q p D I d A' d posp posq hd_dvd hI hd_lt).eqTrans
      (hcan.eqTrans
        ((project_add_mod_p p q D I Q_A K posp posq hd_dvd hI).eqTrans
          (sum_congr p I
            (project_divided_at q p D I d A d posp posq hd_dvd hI hd_lt).eqSymm
            (.eqRefl _))))
  have hne_proj : Γ ⊢[PRAAx]
      neg (entry (projectJet p I (succ d) Y') d ≐ entry (projectJet p I (succ d) Y) d) := by
    refine .impI ?_
    let Δ_ctx : List (Fm PTm n) :=
      (entry (projectJet p I (succ d) Y') d ≐ entry (projectJet p I (succ d) Y) d) :: Γ
    let P_A := entry (projectJet p I (succ d) Y) d
    have hPA_red : Δ_ctx ⊢[PRAAx] coeffScale p I one P_A ≐ P_A := by
      have hp0 := project_divided_at (Γ := Δ_ctx) q p D I d A d
        posp.wk posq.wk hd_dvd.wk hI.wk hd_lt.wk
      have h1 : Δ_ctx ⊢[PRAAx] coeffScale p I one (scalarVector p I one Q_A) ≐
          scalarVector p I one Q_A := by
        rw [← coordinate_scale]
        exact (scale_mul p I one one Q_A posp.wk).eqTrans
          (by ipra_rw [one_mul one] using [subst_coeffScale])
      exact (scalar_right_congr p I one hp0).eqTrans (h1.eqTrans hp0.eqSymm)
    have hK_red : Δ_ctx ⊢[PRAAx] coeffScale p I one (scalarVector p I one K) ≐
        scalarVector p I one K := by
      rw [← coordinate_scale]
      exact (scale_mul p I one one K posp.wk).eqTrans
        (by ipra_rw [one_mul one] using [subst_coeffScale])
    have h1p : Δ_ctx ⊢[PRAAx] pred p + one ≐ p :=
      (by ipra_ring : Δ_ctx ⊢[PRAAx] pred p + one ≐ succ (pred p)).eqTrans
        (Common.pos_of_one_le posp.wk).eqSymm
    have hnegPA : Δ_ctx ⊢[PRAAx] coeffAdd p I (coeffScale p I (pred p) P_A) P_A ≐ coeffZero p I := by
      refine (sum_congr p I (.eqRefl _) hPA_red.eqSymm).eqTrans ?_
      refine (scalar_add_vec p I (pred p) one P_A posp.wk).eqSymm.eqTrans ?_
      ipra_rw [h1p] using [subst_coeffScale]
      exact ModularCoefficients.coeff_scale_dvd p I p P_A posp.wk
        (dvd_self' (Common.pos_of_one_le posp.wk))
    have hsum_eq : Δ_ctx ⊢[PRAAx] coeffAdd p I P_A (scalarVector p I one K) ≐ P_A :=
      hproj_shift.wk.eqSymm.eqTrans Prf.hyp0
    have hK0 : Δ_ctx ⊢[PRAAx] scalarVector p I one K ≐ coeffZero p I :=
      hK_red.eqSymm.eqTrans
        ((zero_scalar p I one _ posp.wk).eqSymm.eqTrans
          ((sum_congr p I hnegPA.eqSymm hK_red).eqTrans
            ((add_assoc_vec p I _ P_A _ posp.wk).eqTrans
              ((sum_congr p I (.eqRefl _) hsum_eq).eqTrans hnegPA))))
    exact hK_nz.wk.impE hK0
  exact .andI eq' (.andI hdiv' hne_proj)

end IsogenyPrecisionSharpness

end LeanProofs.IPRA.Algebra.FiniteSeries
