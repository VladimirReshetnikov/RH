import IPRADerivations.AnalyticNumberTheory.Robin.Estimates.RobinThreePos
import IPRADerivations.AnalyticNumberTheory.Robin.Names.RobinGammaUpper

/-!
# The upper end `U(n, k)`, `Neg`, and the incompatibility of `Pos` and `Neg` (`robin_ipra_research_2026-11-19`, `eq:neg`)

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `paper/report.tex`, §"Composing the double logarithm":
"The resulting rational interval `[L(n, k), U(n, k)]` contains `B(n)` … `Neg(n, k) :⟺ n ≥ 2 ∧ nU(n, k) < σ(n)` (`eq:neg`; `NegR` here).
… They are mutually incompatible, even when different precisions are used."

The upper end `U(n, k) = (Up − Um)/Ud` is the upper corner of the same program as `RobinThreePos.L`: the upper end
`C₁/D₁ = hi(n, K₁)` of `log n`; if `C₁ ≥ D₁` the double logarithm is at most `hi(C₁/D₁)` and `U = T_{K_e}(γ_hi) · hi(C₁/D₁)`
(`T` the upper exponential name of `RobinExpName`, `γ_hi` of `RobinGammaUpper`); otherwise it is at most `−lo(D₁/C₁) < 0` and
`U = −E_{K_e}(γ_lo) · lo(D₁/C₁)`.

* `gamma_any`: `γ_lo(t, K) ≤ γ_hi(t', K')` for all `t, t', K` and `K' ≥ 2`: the lower names increase in `t` (`lo_t_mono`),
  the upper names decrease (`ghi_step`, by `RobinGamma.step_upper`, and `ghi_mono`);
* `exp_any`: `E_K(x) ≤ T_{K'}(x)` for all `K, K'` and `0 ≤ x ≤ 1`; `e_le_three`: `E_K(x) ≤ 1 + 2x ≤ 3`;
* `lo_pos`, `hi_pos`: for `n ≥ 2` the numerators of `log n`'s ends are at least `1`;
* `lu`: `L(n, k) ≤ U(n, k')` for every `n ≥ 2` and all precisions `k, k'` — all three sign cases of the double logarithm;
* `pos_neg`: `Pos(n, k)` and `Neg(n, k')` are contradictory.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.RobinUpperEnd

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.RobinGamma (Lv Pv dd Pt Qt P_succ' Q_succ dB_at nB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogName (Nz Nz_succ frac_trans L_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval
  (eb eb_spec exp_le loN loD hiN hiD Kp lo_mono lo_le_hi_any loD_pos hiD_pos dt st Wt c3 c8 st_pos Wt_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinGammaInterval (An Ad Ad_pos sv_pos Wv_pos accumulation_step accumulation_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinGammaUpper
  (gloN gloD ghiN ghiD gamma_consistent gamma_hi_le)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinExpName
  (Ev Ed Fv Tn Td E_zero F_succ F_zero exp_name e_up e_mono Ed_pos Td_pos Ed_congr Ev_congr Tn_congr Td_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinThreePos
  (one_le_of_pos branch lower_branch rr K1 A1 B1 K2 LLn LLd K2' LHn LHd tg Kg gN gD Ke EN ED cnd Lp Lm Ld Pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevBounds (two_pos')
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)
open LeanProofs.IPRA.Signum (sg sg_succ)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Euler's constant across `t` -/

/-- `An_t/Ad_t ≤ An_{t+j}/Ad_{t+j}`. -/
abbrev GF (t j K : PTm n) : Fm PTm n := le (An t K * Ad (t + j) K) (An (t + j) K * Ad t K)

theorem gf_step {t j K : PTm n} (ih : Γ ⊢[PRAAx] GF t j K) : Γ ⊢[PRAAx] GF t (succ j) K :=
  accumulation_step ih

theorem lo_t_mono (t j K : PTm n) : Γ ⊢[PRAAx] GF t j K :=
  accumulation_mono t j K

theorem dd_pos {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) (K : PTm n) : Γ ⊢[PRAAx] dd m K ≐ succ (pred (dd m K)) :=
  pos_mul (Wv_pos hm) (pos_mul (L_pos _ _) (pos_pw (sv_pos m) _))

theorem Qt_pos (t K : PTm n) : Γ ⊢[PRAAx] Qt t (pairT one K) ≐ succ (pred (Qt t (pairT one K))) := by
  refine prod_pos_bounded RobinGamma.dB (pairT one K) t (.allI (.impI ?_))
  simp only [shift_pairT, show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
  exact pos_of_eq_succ ((dB_at _ one _).eqTrans (dd_pos (le_add_right one _) _))

theorem ghiD_pos (t K : PTm n) : Γ ⊢[PRAAx] ghiD t K ≐ succ (pred (ghiD t K)) :=
  let hM : Γ ⊢[PRAAx] one + t ≐ succ (pred (one + t)) := pos_of_one_le (by ipra_le 𝔞 t)
  pos_mul (pos_mul (pos_of_one_le (by ipra_le 11 : Γ ⊢[PRAAx] le one (two * two * succ two : PTm n))) (pos_mul hM hM)) (Qt_pos t K)

theorem gloD_pos (t K : PTm n) : Γ ⊢[PRAAx] gloD t K ≐ succ (pred (gloD t K)) := pos_mul two_pos' (Ad_pos _ _)

/-- `γ_hi(t + 1, K') ≤ γ_hi(t, K')` for `K' ≥ 2`. -/
theorem ghi_step (t j : PTm n) :
    Γ ⊢[PRAAx] le (ghiN (succ t) (succ (succ j)) * ghiD t (succ (succ j)))
      (ghiN t (succ (succ j)) * ghiD (succ t) (succ (succ j))) := by
  have eQ := natEq ((Q_succ (Γ := Γ) t (pairT one (succ (succ j)))).eqTrans (congrMul (.eqRefl _) (dB_at t one _)))
  have eP := natEq ((P_succ' (Γ := Γ) t (pairT one (succ (succ j)))).eqTrans
    (congrAdd (congrMul (.eqRefl _) (dB_at t one _)) (congrMul (nB_at t one _) (.eqRefl _))))
  have h := RobinGamma.step_upper (Γ := Γ) (one + t) j
  ipra_le 12 * 𝔞 (Qt t (pairT one (succ (succ j))) * Qt t (pairT one (succ (succ j)))) * sl h with
    -(144 * (1 + 𝔞 t) ^ 2 * (2 + 𝔞 t) ^ 2 * 𝔞 (Qt t (pairT one (succ (succ j))))) * eP +
      (12 * (2 + 𝔞 t) ^ 2 * (6 * (1 + 𝔞 t) ^ 2 * 𝔞 (Qt t (pairT one (succ (succ j)))) +
          12 * (1 + 𝔞 t) ^ 2 * 𝔞 (Pt t (pairT one (succ (succ j)))) + 𝔞 (Qt t (pairT one (succ (succ j))))) -
        (6 * (2 + 𝔞 t) ^ 2 + 1) * 12 * (1 + 𝔞 t) ^ 2 * 𝔞 (Qt t (pairT one (succ (succ j))))) * eQ

theorem ghiN_congr {t t' : PTm n} (K : PTm n) (e : Γ ⊢[PRAAx] t ≐ t') : Γ ⊢[PRAAx] ghiN t K ≐ ghiN t' K :=
  let eM := congrMul (congrAdd (.eqRefl one) e) (congrAdd (.eqRefl one) e)
  let eQ := congrAp2 (prodF RobinGamma.dB) e (.eqRefl (pairT one K))
  congrAdd (congrAdd (congrMul (congrMul (.eqRefl _) eM) eQ) (congrMul (congrMul (.eqRefl _) eM) (congrAp2 _ e (.eqRefl _)))) eQ

theorem ghiD_congr {t t' : PTm n} (K : PTm n) (e : Γ ⊢[PRAAx] t ≐ t') : Γ ⊢[PRAAx] ghiD t K ≐ ghiD t' K :=
  congrMul (congrMul (.eqRefl _) (congrMul (congrAdd (.eqRefl _) e) (congrAdd (.eqRefl _) e))) (congrAp2 _ e (.eqRefl _))

abbrev HF (t i K : PTm n) : Fm PTm n := le (ghiN (t + i) K * ghiD t K) (ghiN t K * ghiD (t + i) K)

/-- `γ_hi(t + i, K') ≤ γ_hi(t, K')` for `K' ≥ 2`. -/
theorem ghi_mono (t i j : PTm n) : Γ ⊢[PRAAx] HF t i (succ (succ j)) := by
  have hall : Γ ⊢[PRAAx] Fm.all (HF (Syn.shift t) (var 0) (succ (succ (Syn.shift j)))) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_ap2, subst_pairT]
    · exact le_congr (congrMul (ghiN_congr _ (add_zero t)).eqSymm (.eqRefl _))
        (congrMul (.eqRefl _) (ghiD_congr _ (add_zero t)).eqSymm) (le_refl _)
    · let Δ : List (Fm PTm (n + 1)) := HF (Syn.shift t) (var 0) (succ (succ (Syn.shift j))) :: Γ.map Fm.shift
      have e : Δ ⊢[PRAAx] succ (Syn.shift t + var 0) ≐ Syn.shift t + succ (var 0) := (add_succ _ _).eqSymm
      exact le_congr (congrMul (ghiN_congr _ e) (.eqRefl _)) (congrMul (.eqRefl _) (ghiD_congr _ e))
        (frac_trans (ghiD_pos _ _) (ghi_step (Γ := Δ) (Syn.shift t + var 0) (Syn.shift j)) Prf.hyp0)
  simpa [Syn.subst_inst_shift] using Prf.allE i hall

/-- `γ_lo(t, K) ≤ γ_hi(t', K')` for all `t, t', K` and `K' ≥ 2`. -/
theorem gamma_any (t t' K j : PTm n) :
    Γ ⊢[PRAAx] le (gloN t K * ghiD t' (succ (succ j))) (ghiN t' (succ (succ j)) * gloD t K) := by
  refine .orE (le_total t t') ?_ ?_
  · let C : List (Fm PTm n) := le t t' :: Γ
    have et : C ⊢[PRAAx] t + monus t' t ≐ t' := (eq_add_of_le Prf.hyp0).eqSymm
    have g' : C ⊢[PRAAx] le (An t K * Ad t' K) (An t' K * Ad t K) :=
      le_congr (congrMul (.eqRefl _) (congrAp2 _ et (.eqRefl _))) (congrMul (congrAp2 _ et (.eqRefl _)) (.eqRefl _))
        (lo_t_mono (Γ := C) t (monus t' t) K)
    exact frac_trans (gloD_pos t' K) (by ipra_le 4 * sl g') (gamma_consistent t' K _)
  · let C : List (Fm PTm n) := le t' t :: Γ
    have et : C ⊢[PRAAx] t' + monus t t' ≐ t := (eq_add_of_le Prf.hyp0).eqSymm
    exact frac_trans (ghiD_pos t _) (gamma_consistent t K _)
      (le_congr (congrMul (ghiN_congr _ et) (.eqRefl _)) (congrMul (.eqRefl _) (ghiD_congr _ et)) (ghi_mono (Γ := C) t' (monus t t') j))

/-- `γ_hi ≤ 1`. -/
theorem ghi_le_one (t j : PTm n) : Γ ⊢[PRAAx] le (ghiN t (succ (succ j))) (ghiD t (succ (succ j))) :=
  mul_le_cancel (d' := num 11) (le_trans (gamma_hi_le t j)
    (mul_le_mul_right (ghiD t (succ (succ j))) (by ipra_le 5 : Γ ⊢[PRAAx] le (num 7 : PTm n) (num 12))))

/-- `γ_lo ≤ 1`, from `γ_lo ≤ γ_hi ≤ 7/12`. -/
theorem glo_le_one (t K j : PTm n) : Γ ⊢[PRAAx] le (gloN t K) (gloD t K) :=
  mul_le_cancel_at (ghiD_pos t (succ (succ j)))
    (le_congr (mul_comm _ _) (.eqRefl _) (le_trans (gamma_any t t K j) (mul_le_mul_right (gloD t K) (ghi_le_one t j))))

/-! ## The exponential across precisions -/

/-- `E_K(x) ≤ T_{K'}(x)` for all `K, K'`, `0 ≤ x = p/q ≤ 1`. -/
theorem exp_any {p q : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hpq : Γ ⊢[PRAAx] le p q) (K K' : PTm n) :
    Γ ⊢[PRAAx] le (Ev K p q * Td K' q) (Tn K' p q * Ed K q) := by
  refine .orE (le_total K K') ?_ ?_
  · have eK : (le K K' :: Γ) ⊢[PRAAx] K + monus K' K ≐ K' := (eq_add_of_le Prf.hyp0).eqSymm
    exact frac_trans (Ed_pos hq.wk K') (le_congr (congrMul (.eqRefl _) (Ed_congr _ eK)) (congrMul (Ev_congr _ _ eK) (.eqRefl _))
      (exp_name hq.wk hpq.wk K (monus K' K)).andE₁.andE₁) (e_up K' p q)
  · have eK : (le K' K :: Γ) ⊢[PRAAx] K' + monus K K' ≐ K := (eq_add_of_le Prf.hyp0).eqSymm
    exact frac_trans (Td_pos hq.wk K) (e_up K p q) (le_congr (congrMul (Tn_congr _ _ eK) (.eqRefl _))
      (congrMul (.eqRefl _) (Td_congr _ eK)) (exp_name hq.wk hpq.wk K' (monus K K')).andE₁.andE₂)

/-- `E_K(x) ≤ T_0(x) = 1 + 2x ≤ 3` for `0 ≤ x ≤ 1`. -/
theorem e_le_three {p q : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hpq : Γ ⊢[PRAAx] le p q) (K : PTm n) :
    Γ ⊢[PRAAx] le (Ev K p q) (num 3 * Ed K q) := by
  have h := exp_any hq hpq K zero
  have E0 := natEq (E_zero (Γ := Γ) p q)
  have P1 := natEq (pw_one (Γ := Γ) p)
  have Q1 := natEq (pw_one (Γ := Γ) q)
  have F1 := natEq ((F_succ (Γ := Γ) zero).eqTrans ((congrMul (.eqRefl _) F_zero).eqTrans
    (by ipra_ring : Γ ⊢[PRAAx] succ zero * one ≐ one)))
  have c : Γ ⊢[PRAAx] le (q * Ev K p q) (q * (num 3 * Ed K q)) := by
    ipra_le sl h + 2 * 𝔞 (Ed K q) * sl hpq with
      -(𝔞 q * 𝔞 (Fv K) * 𝔞 (pw q K)) * E0 - 2 * 𝔞 (Fv K) * 𝔞 (pw q K) * P1 +
        𝔞 (Ev K p q) * 𝔞 (pw q (succ zero)) * F1 + 𝔞 (Ev K p q) * Q1
  exact mul_le_cancel_at hq c

/-! ## Positivity of the logarithm numerators -/

theorem eb_ge_one {N : PTm n} (hN : Γ ⊢[PRAAx] le two N) : Γ ⊢[PRAAx] le one (eb N one) :=
  exp_le (le_refl _) (le_congr ((one_mul (pw two one)).eqTrans (pw_one two)).eqSymm (.eqRefl _) hN)
    (eb_spec (le_refl _) (le_trans Common.one_le_two hN)).andE₂ (le_refl _)

private theorem correction_factors (K : PTm n) :
    (Γ ⊢[PRAAx] le one (Lv K zero)) ∧ (Γ ⊢[PRAAx] le one (Pv K one)) ∧
      (Γ ⊢[PRAAx] le one (c3 * c3)) :=
  ⟨one_le_of_pos (L_pos K zero), one_le_of_pos (pw_pos' (Common.succ_pos zero) (succ (two * K))),
    Common.one_le_mul _ _ (Common.one_le_succ two) (Common.one_le_succ two)⟩

theorem nz3_pos (K : PTm n) : Γ ⊢[PRAAx] le one (Nz (succ K) one c3) :=
  let ⟨l, power, square⟩ := correction_factors (Γ := Γ) K
  le_congr (.eqRefl _) (Nz_succ _ _ _).eqSymm
    (le_trans (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two l) power) square) (le_add_left _ _))

theorem un3_pos (K : PTm n) : Γ ⊢[PRAAx] le one (RobinLogName.Un K one c3 c8) :=
  let ⟨l, power, square⟩ := correction_factors (Γ := Γ) K
  le_trans (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two power) square) l) (le_add_left _ _)

/-- `log n ≥ lo ≥ 1/D` for `n ≥ 2`: the lower numerator is positive. -/
theorem lo_pos {N K : PTm n} (hN : Γ ⊢[PRAAx] le two N) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le one (loN N one K) :=
  le_trans (Common.one_le_mul _ _ (Common.one_le_mul _ _ (eb_ge_one hN)
      (le_congr (.eqRefl _) (RobinLogName.Nz_congr _ _ (pos_of_one_le hK)).eqSymm (nz3_pos (pred K))))
    (one_le_of_pos (RobinLogName.Dz_pos (st_pos (le_refl _) (le_trans Common.one_le_two hN)) K (dt N one)))) (le_add_right _ _)

theorem hi_pos {N K : PTm n} (hN : Γ ⊢[PRAAx] le two N) : Γ ⊢[PRAAx] le one (hiN N one K) :=
  let hN1 := le_trans Common.one_le_two hN
  le_trans (Common.one_le_mul _ _ (Common.one_le_mul _ _ (eb_ge_one hN) (un3_pos K))
    (one_le_of_pos (RobinLogName.Ud_pos (st_pos (le_refl _) hN1) (Wt_pos (le_refl _) hN1) K (dt N one)))) (le_add_right _ _)

/-! ## The upper end and `Neg` -/

/-- `log n ≤ C₁/D₁`. -/
abbrev C1 (N k : PTm n) : PTm n := hiN N one (K1 N k)
abbrev D1 (N k : PTm n) : PTm n := hiD N one (K1 N k)
abbrev K3 (N k : PTm n) : PTm n := Kp (C1 N k) (D1 N k) (rr N k)
/-- `log log n ≤ UHn/UHd` when `C₁ ≥ D₁`. -/
abbrev UHn (N k : PTm n) : PTm n := hiN (C1 N k) (D1 N k) (K3 N k)
abbrev UHd (N k : PTm n) : PTm n := hiD (C1 N k) (D1 N k) (K3 N k)
abbrev K3' (N k : PTm n) : PTm n := Kp (D1 N k) (C1 N k) (rr N k)
/-- `log log n ≤ −ULn/ULd` when `C₁ < D₁`. -/
abbrev ULn (N k : PTm n) : PTm n := loN (D1 N k) (C1 N k) (K3' N k)
abbrev ULd (N k : PTm n) : PTm n := loD (D1 N k) (C1 N k) (K3' N k)
/-- `γ ≤ gHn/gHd` and `e^γ ≤ EhN/EhD = T_{K_e}(gHn/gHd)`. -/
abbrev gHn (N k : PTm n) : PTm n := ghiN (tg N k) (Kg N k)
abbrev gHd (N k : PTm n) : PTm n := ghiD (tg N k) (Kg N k)
abbrev EhN (N k : PTm n) : PTm n := Tn (Ke N k) (gHn N k) (gHd N k)
abbrev EhD (N k : PTm n) : PTm n := Td (Ke N k) (gHd N k)
/-- The case test: `1` iff `C₁ < D₁`. -/
abbrev cndU (N k : PTm n) : PTm n := sg (monus (D1 N k) (C1 N k))
/-- `U(n, k) = (Uup − Uum)/Uud`. -/
abbrev Uup (N k : PTm n) : PTm n := monus one (cndU N k) * (EhN N k * UHn N k)
abbrev Uum (N k : PTm n) : PTm n := cndU N k * (EN N k * ULn N k)
abbrev Uud (N k : PTm n) : PTm n := monus one (cndU N k) * (EhD N k * UHd N k) + cndU N k * (ED N k * ULd N k)

/-- When the upper logarithm is at least one, read the nonnegative branch. -/
theorem upper_branch {N k : PTm n} (h : Γ ⊢[PRAAx] le (D1 N k) (C1 N k)) :
    Γ ⊢[PRAAx] Uup N k ≐ EhN N k * UHn N k ⋏ (Uum N k ≐ zero ⋏ Uud N k ≐ EhD N k * UHd N k) :=
  branch h (EhN N k * UHn N k) (EN N k * ULn N k) (EhD N k * UHd N k) (ED N k * ULd N k)

/-- `eq:neg`: `Neg(n, k) :⟺ n ≥ 2 ∧ n U(n, k) < σ(n)`, cleared: `n·Uup < σ(n)·Uud + n·Uum`. -/
def NegR (N k : PTm n) : Fm PTm n := le two N ⋏ lt (N * Uup N k) (sig N * Uud N k + N * Uum N k)

/-! ## `L ≤ U` -/

theorem one_le_monus {x y : PTm n} (h : Γ ⊢[PRAAx] lt y x) : Γ ⊢[PRAAx] le one (monus x y) :=
  Common.one_le_monus_of_lt y x h

/-- With `c ≥ 1`, the case split selects the second branch. -/
theorem branch1 {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) (X Y Z W : PTm n) :
    Γ ⊢[PRAAx] monus one (sg c) * X ≐ zero ⋏ (sg c * Y ≐ Y ⋏ monus one (sg c) * Z + sg c * W ≐ W) :=
  let s1 := (Common.congrSg (pos_of_one_le hc)).eqTrans (sg_succ _)
  let m0 := (congrMonus (.eqRefl one) s1).eqTrans (monus_self _)
  let read (a : PTm n) := (congrMul s1 (.eqRefl a)).eqTrans (one_mul _)
  .andI (mul_eq_zero_of_left m0) (.andI (read Y) ((congrAdd (mul_eq_zero_of_left m0) (read W)).eqTrans (zero_add _)))

private theorem upper_negative_branch {N k : PTm n} (h : Γ ⊢[PRAAx] lt (C1 N k) (D1 N k)) :
    Γ ⊢[PRAAx] Uup N k ≐ zero ⋏ (Uum N k ≐ EN N k * ULn N k ⋏ Uud N k ≐ ED N k * ULd N k) :=
  branch1 (one_le_monus h) (EhN N k * UHn N k) (EN N k * ULn N k) (EhD N k * UHd N k) (ED N k * ULd N k)

theorem cancel_le {x y z w : PTm n} (hz : Γ ⊢[PRAAx] z ≐ succ (pred z)) (h1 : Γ ⊢[PRAAx] le z w)
    (h2 : Γ ⊢[PRAAx] le (w * x) (y * z)) : Γ ⊢[PRAAx] le x y :=
  mul_le_cancel_at hz (le_trans (mul_le_mul_right x h1) (le_congr (.eqRefl _) (mul_comm y z) h2))

theorem comm2 {a b c d : PTm n} (h : Γ ⊢[PRAAx] le (a * b) (c * d)) : Γ ⊢[PRAAx] le (b * a) (d * c) :=
  le_congr (mul_comm a b) (mul_comm c d) h

theorem prod_frac {a b c d e f g h : PTm n} (h1 : Γ ⊢[PRAAx] le (a * d) (c * b)) (h2 : Γ ⊢[PRAAx] le (e * h) (g * f)) :
    Γ ⊢[PRAAx] le ((a * e) * (d * h)) ((c * g) * (b * f)) :=
  le_congr (EulerProduct.mul_mul_mul_comm _ _ _ _) (EulerProduct.mul_mul_mul_comm _ _ _ _) (le_mul_mono h1 h2)

theorem lu_pp {X1 X2 Y1 Y2 : PTm n} (h : Γ ⊢[PRAAx] le (X1 * Y2) (Y1 * X2)) :
    Γ ⊢[PRAAx] le (X1 * Y2 + zero * X2) (Y1 * X2 + zero * Y2) :=
  le_congr (add_eq_of_right_zero (zero_mul _)).eqSymm (add_eq_of_right_zero (zero_mul _)).eqSymm h

theorem lu_triv (a b c d : PTm n) : Γ ⊢[PRAAx] le (zero * a + zero * b) (c + d) :=
  le_congr ((add_eq_of_left_zero (zero_mul a)).eqTrans (zero_mul b)).eqSymm (.eqRefl _) (zero_le _)

theorem lu_nn {E D A B C X : PTm n} (he : Γ ⊢[PRAAx] le E (num 3 * D)) (hl : Γ ⊢[PRAAx] le (A * B) (C * X)) :
    Γ ⊢[PRAAx] le (zero * (D * X) + (E * A) * B) (zero * B + (c3 * C) * (D * X)) :=
  le_congr ((mul_assoc _ _ _).eqSymm.eqTrans (add_eq_of_left_zero (zero_mul _)).eqSymm)
    ((EulerProduct.mul_mul_mul_comm _ _ _ _).eqTrans (add_eq_of_left_zero (zero_mul _)).eqSymm) (le_mul_mono he hl)

/-- `L(n, k) ≤ U(n, k')` for `n ≥ 2` and all precisions, cleared:
`Lp·Uud + Uum·Ld ≤ Uup·Ld + Lm·Uud`. -/
theorem lu {N : PTm n} (hN : Γ ⊢[PRAAx] le two N) (k k' : PTm n) :
    Γ ⊢[PRAAx] le (Lp N k * Uud N k' + Uum N k' * Ld N k) (Uup N k' * Ld N k + Lm N k * Uud N k') := by
  have h1 : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl _; have hN1 := le_trans Common.one_le_two hN
  have hA1 : Γ ⊢[PRAAx] le one (A1 N k) := lo_pos hN (by ipra_le 𝔞 (rr N k) + 𝔞 (eb N one) + 3)
  have hB1 : Γ ⊢[PRAAx] le one (B1 N k) := one_le_of_pos (loD_pos h1 hN1 (K1 N k))
  have hC1 : Γ ⊢[PRAAx] le one (C1 N k') := hi_pos hN
  have hD1 : Γ ⊢[PRAAx] le one (D1 N k') := one_le_of_pos (hiD_pos h1 hN1 (K1 N k'))
  have hAC : Γ ⊢[PRAAx] le (A1 N k * D1 N k') (C1 N k' * B1 N k) := lo_le_hi_any h1 hN1 (K1 N k) (K1 N k')
  refine .orE (lt_or_le (A1 N k) (B1 N k)) ?_ ?_
  · let C : List (Fm PTm n) := lt (A1 N k) (B1 N k) :: Γ
    have hAB : C ⊢[PRAAx] le (A1 N k) (B1 N k) := le_of_lt Prf.hyp0
    have bL := branch1 (one_le_monus (Prf.hyp0 : C ⊢[PRAAx] lt (A1 N k) (B1 N k)))
      (EN N k * LLn N k) (c3 * LHn N k) (ED N k * LLd N k) (LHd N k)
    refine .orE (lt_or_le (C1 N k') (D1 N k')) ?_ ?_
    · let C' : List (Fm PTm n) := lt (C1 N k') (D1 N k') :: C
      have bU := upper_negative_branch (Prf.hyp0 : C' ⊢[PRAAx] lt (C1 N k') (D1 N k'))
      exact le_congr
        (congrAdd (congrMul bL.wk.andE₁ bU.andE₂.andE₂) (congrMul bU.andE₂.andE₁ bL.wk.andE₂.andE₂)).eqSymm
        (congrAdd (congrMul bU.andE₁ bL.wk.andE₂.andE₂) (congrMul bL.wk.andE₂.andE₁ bU.andE₂.andE₂)).eqSymm
        (lu_nn (e_le_three (gloD_pos _ _) (glo_le_one _ _ (two * rr N k')) (Ke N k'))
          (frac_trans (loD_pos hA1.wk.wk hAB.wk (K3' N k'))
            (lo_mono hC1.wk.wk (le_of_lt (Prf.hyp0 : C' ⊢[PRAAx] lt (C1 N k') (D1 N k'))) hA1.wk.wk hAB.wk (comm2 hAC.wk.wk) (K3' N k'))
            (lo_le_hi_any hA1.wk.wk hAB.wk (K3' N k') (K2' N k))))
    · have bU := upper_branch (Prf.hyp0 : le (D1 N k') (C1 N k') :: C ⊢[PRAAx] le (D1 N k') (C1 N k'))
      exact le_congr (congrAdd (congrMul bL.wk.andE₁ (.eqRefl _)) (congrMul bU.andE₂.andE₁ (.eqRefl _))).eqSymm (.eqRefl _)
        (lu_triv (Uud N k') (Ld N k) (Uup N k' * Ld N k) (Lm N k * Uud N k'))
  · let C : List (Fm PTm n) := le (B1 N k) (A1 N k) :: Γ
    have hBA : C ⊢[PRAAx] le (B1 N k) (A1 N k) := Prf.hyp0
    have hDC : C ⊢[PRAAx] le (D1 N k') (C1 N k') := cancel_le (loD_pos (Γ := C) h1.wk hN1.wk (K1 N k)) hBA hAC.wk
    have bL := lower_branch hBA; have bU := upper_branch hDC; have hgH' := ghiD_pos (Γ := C) (tg N k') (Kg N k')
    exact le_congr
      (congrAdd (congrMul bL.andE₁ bU.andE₂.andE₂) (congrMul bU.andE₂.andE₁ bL.andE₂.andE₂)).eqSymm
      (congrAdd (congrMul bU.andE₁ bL.andE₂.andE₂) (congrMul bL.andE₂.andE₁ bU.andE₂.andE₂)).eqSymm
      (lu_pp (prod_frac
        (frac_trans (Ed_pos hgH' (Ke N k)) (e_mono (gamma_any (tg N k) (tg N k') (Kg N k) (two * rr N k')) (Ke N k))
          (exp_any hgH' (ghi_le_one _ _) (Ke N k) (Ke N k')))
        (frac_trans (loD_pos hD1.wk hDC (K2 N k)) (lo_mono hB1.wk hBA hD1.wk hDC hAC.wk (K2 N k))
          (lo_le_hi_any hD1.wk hDC (K2 N k) (K3 N k')))))

/-- The upper denominator is positive for `n ≥ 2`. -/
theorem uud_pos {N : PTm n} (hN : Γ ⊢[PRAAx] le two N) (k : PTm n) : Γ ⊢[PRAAx] le one (Uud N k) :=
  let hN1 := le_trans Common.one_le_two hN
  .orE (lt_or_le (C1 N k) (D1 N k))
    (le_congr (.eqRefl _) (upper_negative_branch Prf.hyp0).andE₂.andE₂.eqSymm
      (one_le_of_pos (pos_mul (Ed_pos (gloD_pos (tg N k) (Kg N k)) (Ke N k))
        (loD_pos (hi_pos hN).wk (le_of_lt Prf.hyp0) (K3' N k)))))
    (le_congr (.eqRefl _) (upper_branch Prf.hyp0).andE₂.andE₂.eqSymm
      (one_le_of_pos (pos_mul (Td_pos (ghiD_pos (tg N k) (Kg N k)) (Ke N k))
        (hiD_pos (one_le_of_pos (hiD_pos (le_refl one) hN1 (K1 N k))).wk Prf.hyp0 (K3 N k)))))

theorem incomp_gen {s N Lp Lm Ld Up Um Ud : PTm n} (φ : Fm PTm n) (hP : Γ ⊢[PRAAx] lt (s * Ld + N * Lm) (N * Lp))
    (hN : Γ ⊢[PRAAx] lt (N * Up) (s * Ud + N * Um)) (hLU : Γ ⊢[PRAAx] le (Lp * Ud + Um * Ld) (Up * Ld + Lm * Ud))
    (hUd : Γ ⊢[PRAAx] le one Ud) : Γ ⊢[PRAAx] φ := by
  have m1 := le_mul_mono (hP : Γ ⊢[PRAAx] le (succ (s * Ld + N * Lm)) (N * Lp)) (le_refl Ud)
  have m2 := le_mul_mono (hN : Γ ⊢[PRAAx] le (succ (N * Up)) (s * Ud + N * Um)) (le_refl Ld)
  have m3 := le_mul_mono (le_refl N) hLU
  exact lt_irrefl zero _ (by ipra_le sl m1 + sl m2 + sl m3 + sl hUd + 𝔞 Ld)

/-- `Pos(n, k)` and `Neg(n, k')` are incompatible, even at different precisions. -/
theorem pos_neg {N k k' : PTm n} (φ : Fm PTm n) (hP : Γ ⊢[PRAAx] Pos N k) (hN : Γ ⊢[PRAAx] NegR N k') :
    Γ ⊢[PRAAx] φ :=
  incomp_gen φ hP.andE₂ hN.andE₂ (lu hP.andE₁ k k') (uud_pos hP.andE₁ k')

end LeanProofs.IPRA.AnalyticNumberTheory.RobinUpperEnd
