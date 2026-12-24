import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialLcm

/-!
# Exact Dyadic Factoring of `lcmu(2M)` and Telescoping Parity Doubling for `lcmLayers`

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` and
`Riemann/` (zero `GRH/` and zero `Riemann/` imports).

1. **Exact Dyadic Identity for `lcmu` (`LcmUpto` × `BinomialLcm.Pw`)**:
   - `val_lcmu_mono`: `M ≤ N → prime q → v_q(lcmu M) ≤ v_q(lcmu N)`
   - `lcmu_dvd_lcmu_of_le`, `lcmu_le_lcmu_of_le`
   - `val_Pw`: `prime q → v_q(Pw M) = [M < q^{v_q(lcmu(2M))}] · [q < 2M + 1]`
   - `val_lcmu_two_mul`: `prime q → v_q(lcmu(2M)) = v_q(lcmu M) + v_q(Pw M)`
   - `lcmu_two_mul_dvd`, `lcmu_mul_Pw_dvd`, `lcmu_two_mul_eq`:
     `lcmu (2M) = lcmu M · BinomialLcm.Pw M` for **every** `M`.

2. **Telescoping Parity Doubling Sandwich for `lcmLayers`**:
   For `lcmLayers D m := ∏_{r < m} lcmu(⌊D / (r + 1)⌋)`:
   - `lcmLayers_pos`, `val_lcmLayers` (`v_q(lcmLayers D m) = layers q D m`)
   - `lcmLayers_two_mul_split`:
     `lcmLayers D (2m) = lcmLayersOdd D m · lcmLayersEven D m`
   - `quo_two_mul_cancel`: `1 ≤ b → ⌊2D / (2b)⌋ = ⌊D / b⌋`
   - `lcmLayersEven_four_eq`: `lcmLayersEven (4D) m = lcmLayers (2D) m`
   - `lcmLayers_dvd_odd`: `lcmLayers (2D) m ∣ lcmLayersOdd (4D) m`
   - `lcmLayersOdd_succ_dvd_lead_mul`:
     `lcmLayersOdd (4D) (r + 1) ∣ lcmu (4D) · lcmLayers (2D) r`
   - `lcmLayers_doubling_dvd_lower`:
     `lcmLayers (2D) m ^ 2 ∣ lcmLayers (4D) (2m)`
   - `lcmLayers_doubling_dvd_upper`:
     `lcmLayers (4D) (2m) ∣ lcmu (4D) · lcmLayers (2D) m ^ 2`
   - `lcmLayers_doubling_le_lower`, `lcmLayers_doubling_le_upper`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LcmDoubling

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_of_prime prime_of_isP subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm
  (cB Pw XE inst2_cB inst2_XE val_PE dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto
  (lcmu lcmuF lcmu_pos pw_val_le_of_pos le_val_of_pow_le val_le_of_lt_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm (layers layers_succ subst_layers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pos_mul' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  Combinatorics.Binomial.pos_mul ha hb

private theorem congrLcmu {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] lcmu a ≐ lcmu b :=
  congrAp2 lcmuF h (.eqRefl zero)

private theorem quo_one_eq (D : PTm n) : Γ ⊢[PRAAx] quo D one ≐ D := by
  have h1 := div_mod_at (Γ := Γ) (x := D) (y := one) Common.one_pos
  have hr0 : Γ ⊢[PRAAx] rem D one ≐ zero :=
    le_antisymm (Order.le_of_lt_succ h1.andE₂) (zero_le _)
  exact ((one_mul _).eqSymm.eqTrans ((add_zero _).eqSymm.eqTrans
    ((congrAdd (.eqRefl _) hr0.eqSymm).eqTrans h1.andE₁.eqSymm)))

private theorem dvd_of_eq' {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] dvd a b :=
  dvd_of_multiple (h.eqSymm.eqTrans (Common.mul_one_right a).eqSymm)

private theorem dvd_one_left' (a : PTm n) : Γ ⊢[PRAAx] dvd one a :=
  dvd_of_multiple (one_mul a).eqSymm

private theorem dvd_mul_congr {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] dvd a b) (h2 : Γ ⊢[PRAAx] dvd c d) :
    Γ ⊢[PRAAx] dvd (a * c) (b * d) :=
  dvd_mul_pair h1 h2

-- ============================================================================
-- Section 1: Monotonicity and exact dyadic factoring lcmu(2M) = lcmu(M) * Pw(M)
-- ============================================================================

/-- Prime valuations of `lcmu` are monotone. -/
theorem val_lcmu_mono {q M N : PTm n} (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] le (val q (lcmu M)) (val q (lcmu N)) := by
  ipra_cases (zero_or_succ (val q (lcmu M))) as [hz, hs] with [hq, h]
  · exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · exact le_val_of_pow_le hq (le_trans (pw_val_le_of_pos hq hs) h)

/-- `M ≤ N → lcmu M ∣ lcmu N`. -/
theorem lcmu_dvd_lcmu_of_le {M N : PTm n} (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] dvd (lcmu M) (lcmu N) := by
  refine dvd_of_all_val_le (lcmu_pos M) (lcmu_pos N) (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hle : Δ ⊢[PRAAx] le (Syn.shift M) (Syn.shift N) := (Order.shift_le h).wk
  have hl : Syn.shift (lcmu M) = lcmu (Syn.shift M) := by simp [Syn.shift, lcmu]
  have hr : Syn.shift (lcmu N) = lcmu (Syn.shift N) := by simp [Syn.shift, lcmu]
  rw [hl, hr]
  exact val_lcmu_mono hq hle

/-- `M ≤ N → lcmu M ≤ lcmu N`. -/
theorem lcmu_le_lcmu_of_le {M N : PTm n} (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] le (lcmu M) (lcmu N) :=
  dvd_le_of_pos (lcmu_dvd_lcmu_of_le h) (lcmu_pos N)

/-- Exact prime valuation of `BinomialLcm.Pw M` for any prime `q` and any `M`. -/
theorem val_Pw {q : PTm n} (M : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (Pw M) ≐
      sg (monus (pw q (val q (lcmu (two * M)))) M) * sg (monus (succ (two * M)) q) := by
  refine (val_PE hq cB (succ (two * M)) M).eqTrans ?_
  have hxe : Γ ⊢[PRAAx] inst2 (XE cB) q M ≐
      sg (monus (pw q (val q (lcmu (two * M)))) M) := by
    rw [inst2_XE, inst2_cB]
    exact (congrMul (isP_of_prime hq) (.eqRefl _)).eqTrans (one_mul _)
  exact congrMul hxe (.eqRefl _)

/-- For every prime `q` and every `M`,
`v_q(lcmu (2M)) = v_q(lcmu M) + v_q(Pw M)`. -/
theorem val_lcmu_two_mul {q : PTm n} (M : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (lcmu (two * M)) ≐ val q (lcmu M) + val q (Pw M) := by
  have hM_le : Γ ⊢[PRAAx] le M (two * M) := by ipra_le 𝔞 M
  have hmono := val_lcmu_mono hq hM_le
  have hvp := val_Pw M hq
  ipra_cases (zero_or_succ (val q (lcmu (two * M)))) as [hz, hs] with [hq, hmono, hvp]
  · let Δ0 : List (Fm PTm n) := (val q (lcmu (two * M)) ≐ zero) :: Γ
    have he1 : Δ0 ⊢[PRAAx] val q (lcmu M) ≐ zero :=
      le_antisymm (le_congr (.eqRefl _) hz hmono) (zero_le _)
    have hpw0 : Δ0 ⊢[PRAAx] val q (Pw M) ≐ zero := by
      ipra_cases (zero_or_succ M) as [hM0, hM1] with [hq, hz, hvp]
      · let Δ00 : List (Fm PTm n) := (M ≐ zero) :: Δ0
        have hlt : Δ00 ⊢[PRAAx] le (succ (two * M)) q :=
          le_congr ((congrSucc (mul_eq_zero_of_right hM0)).eqSymm) (.eqRefl q)
            (le_trans Common.one_le_two hq.andE₁)
        have hsg0 : Δ00 ⊢[PRAAx] sg (monus (succ (two * M)) q) ≐ zero := Totatives.sg_le hlt
        exact hvp.eqTrans (mul_eq_zero_of_right hsg0)
      · have hle1 : (M ≐ succ (pred M)) :: Δ0 ⊢[PRAAx] le (pw q (val q (lcmu (two * M)))) M :=
          le_congr ((congrAp2 powF hz (.eqRefl q)).eqTrans (pw_zero q)).eqSymm (.eqRefl M)
            (le_congr (.eqRefl one) hM1.eqSymm (Common.one_le_succ _))
        have hsg0 : (M ≐ succ (pred M)) :: Δ0 ⊢[PRAAx]
            sg (monus (pw q (val q (lcmu (two * M)))) M) ≐ zero :=
          Totatives.sg_le hle1
        exact hvp.eqTrans (mul_eq_zero_of_left hsg0)
    exact hz.eqTrans ((congrAdd he1 hpw0).eqTrans (zero_add zero)).eqSymm
  · let Δ1 : List (Fm PTm n) := (val q (lcmu (two * M)) ≐ succ (pred (val q (lcmu (two * M))))) :: Γ
    let e2 := val q (lcmu (two * M))
    let e1 := val q (lcmu M)
    let k := pred e2
    have hpow_le : Δ1 ⊢[PRAAx] le (pw q e2) (two * M) := pw_val_le_of_pos hq hs
    have hq_le_2M : Δ1 ⊢[PRAAx] le q (two * M) :=
      le_trans (le_congr (pw_one q) (.eqRefl _)
        (pw_le_pw_exp (le_trans Common.one_le_two hq.andE₁)
          (le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ k)))) hpow_le
    have hsg_hi : Δ1 ⊢[PRAAx] sg (monus (succ (two * M)) q) ≐ one :=
      Totatives.sg_lt (Order.lt_succ_of_le hq_le_2M)
    have hvp1 : Δ1 ⊢[PRAAx] val q (Pw M) ≐ sg (monus (pw q e2) M) :=
      hvp.eqTrans ((congrMul (.eqRefl _) hsg_hi).eqTrans (Common.mul_one_right _))
    ipra_cases (lt_or_le M (pw q e2)) as [hbig, hsmall] with [hq, hmono, hs, hpow_le, hvp1]
    · -- `M < q^{e2} ≤ 2M` gives `e1 < e2` and `q^{e2 - 1} ≤ M`, so `e2 = e1 + 1`.
      let Δ1a : List (Fm PTm n) := lt M (pw q e2) :: Δ1
      have he1_le_k : Δ1a ⊢[PRAAx] le e1 k :=
        val_le_of_lt_pow hq (lt_congr (.eqRefl M) (congrAp2 powF hs (.eqRefl q)) hbig)
      have he1_lt : Δ1a ⊢[PRAAx] lt e1 e2 :=
        le_congr (.eqRefl (succ e1)) hs.eqSymm (Order.succ_le_succ he1_le_k)
      have hpw_k : Δ1a ⊢[PRAAx] le (two * pw q k) (two * M) := by
        have hstep : Δ1a ⊢[PRAAx] pw q e2 ≐ q * pw q k :=
          (congrAp2 powF hs (.eqRefl q)).eqTrans ((pw_succ q k).eqTrans (mul_comm _ q))
        have h2q : Δ1a ⊢[PRAAx] le (two * pw q k) (q * pw q k) := mul_le_mul_right (pw q k) hq.andE₁
        exact le_trans h2q (le_congr hstep (.eqRefl _) hpow_le)
      have hk_le : Δ1a ⊢[PRAAx] le k e1 :=
        le_val_of_pow_le hq (Common.mul_cancel_le Common.one_le_two hpw_k)
      have he2_eq : Δ1a ⊢[PRAAx] e2 ≐ e1 + one :=
        le_antisymm
          (le_congr (.eqRefl _) (succ_eq_add_one e1)
            (le_congr hs.eqSymm (.eqRefl _) (Order.succ_le_succ hk_le)))
          (le_congr (succ_eq_add_one e1) (.eqRefl _) he1_lt)
      have hsg1 : Δ1a ⊢[PRAAx] sg (monus (pw q e2) M) ≐ one := Totatives.sg_lt hbig
      exact he2_eq.eqTrans (congrAdd (.eqRefl e1) (hvp1.eqTrans hsg1).eqSymm)
    · -- `q^{e2} ≤ M` gives `e2 = e1` and `v_q(Pw M) = 0`.
      let Δ1b : List (Fm PTm n) := le (pw q e2) M :: Δ1
      have he_eq : Δ1b ⊢[PRAAx] e2 ≐ e1 := le_antisymm (le_val_of_pow_le hq hsmall) hmono
      have hsg0 : Δ1b ⊢[PRAAx] sg (monus (pw q e2) M) ≐ zero := Totatives.sg_le hsmall
      exact he_eq.eqTrans
        (((add_zero e1).eqSymm).eqTrans (congrAdd (.eqRefl e1) (hvp1.eqTrans hsg0).eqSymm))

/-- `lcmu (two * M) ∣ lcmu M * Pw M`. -/
theorem lcmu_two_mul_dvd (M : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmu (two * M)) (lcmu M * Pw M) := by
  have hL := lcmu_pos (Γ := Γ) M
  have hP := BinomialLcm.PE_pos (Γ := Γ) cB (succ (two * M)) M
  refine dvd_of_all_val_le (lcmu_pos (two * M)) (pos_mul' hL hP) (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let Ms := Syn.shift M
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hl : Syn.shift (lcmu (two * M)) = lcmu (two * Ms) := by simp [Ms, Syn.shift, lcmu, two, one]
  have hr : Syn.shift (lcmu M * Pw M) = lcmu Ms * Pw Ms := by
    simp [Ms, Syn.shift, lcmu, Pw, cB, two, one, subst_ap2]
  rw [hl, hr]
  have hvr := ValuationMul.val_mul hq (lcmu_pos (Γ := Δ) Ms)
    (BinomialLcm.PE_pos (Γ := Δ) cB (succ (two * Ms)) Ms)
  exact le_congr (.eqRefl _) ((val_lcmu_two_mul Ms hq).eqTrans hvr.eqSymm) (le_refl _)

/-- `lcmu M * Pw M ∣ lcmu (two * M)`. -/
theorem lcmu_mul_Pw_dvd (M : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmu M * Pw M) (lcmu (two * M)) := by
  have hL := lcmu_pos (Γ := Γ) M
  have hP := BinomialLcm.PE_pos (Γ := Γ) cB (succ (two * M)) M
  refine dvd_of_all_val_le (pos_mul' hL hP) (lcmu_pos (two * M)) (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let Ms := Syn.shift M
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hl : Syn.shift (lcmu M * Pw M) = lcmu Ms * Pw Ms := by
    simp [Ms, Syn.shift, lcmu, Pw, cB, two, one, subst_ap2]
  have hr : Syn.shift (lcmu (two * M)) = lcmu (two * Ms) := by simp [Ms, Syn.shift, lcmu, two, one]
  rw [hl, hr]
  have hvl := ValuationMul.val_mul hq (lcmu_pos (Γ := Δ) Ms)
    (BinomialLcm.PE_pos (Γ := Δ) cB (succ (two * Ms)) Ms)
  exact le_congr ((val_lcmu_two_mul Ms hq).eqTrans hvl.eqSymm) (.eqRefl _) (le_refl _)

/-- **Exact dyadic factoring of `lcmu`**:
`lcmu (2M) = lcmu M · BinomialLcm.Pw M` for every `M`. -/
theorem lcmu_two_mul_eq (M : PTm n) :
    Γ ⊢[PRAAx] lcmu (two * M) ≐ lcmu M * Pw M :=
  le_antisymm
    (dvd_le_of_pos (lcmu_two_mul_dvd M)
      (pos_mul' (lcmu_pos M) (BinomialLcm.PE_pos cB (succ (two * M)) M)))
    (dvd_le_of_pos (lcmu_mul_Pw_dvd M) (lcmu_pos (two * M)))

-- ============================================================================
-- Section 2: Exact parity splitting & telescoping doubling for lcmLayers
-- ============================================================================

/-- Body of `∏_{r < m} lcmu(⌊D / (r + 1)⌋)`. -/
def lcmLayersBody : PTm 2 := lcmu (quo (var 1) (succ (var 0)))

/-- Initial-LCM layers product `∏_{r < m} lcmu(⌊D / (r + 1)⌋)`. -/
def lcmLayers (D m : PTm n) : PTm n := ap2 (prodF lcmLayersBody) m D

/-- Body of `∏_{r < m} lcmu(⌊D / (2r + 1)⌋)`. -/
def lcmLayersOddBody : PTm 2 := lcmu (quo (var 1) (succ (two * var 0)))

/-- Odd-denominator layers `∏_{r < m} lcmu(⌊D / (2r + 1)⌋)`. -/
def lcmLayersOdd (D m : PTm n) : PTm n := ap2 (prodF lcmLayersOddBody) m D

/-- Body of `∏_{r < m} lcmu(⌊D / (2r + 2)⌋)`. -/
def lcmLayersEvenBody : PTm 2 := lcmu (quo (var 1) (succ (succ (two * var 0))))

/-- Even-denominator layers `∏_{r < m} lcmu(⌊D / (2r + 2)⌋)`. -/
def lcmLayersEven (D m : PTm n) : PTm n := ap2 (prodF lcmLayersEvenBody) m D

ipra_subst lcmLayers
ipra_subst lcmLayersOdd
ipra_subst lcmLayersEven

theorem lcmLayersBody_at (D r : PTm n) :
    Γ ⊢[PRAAx] inst2 lcmLayersBody r D ≐ lcmu (quo D (succ r)) := by
  ipra_eval! [lcmLayersBody, lcmu, quo]

theorem lcmLayersOddBody_at (D r : PTm n) :
    Γ ⊢[PRAAx] inst2 lcmLayersOddBody r D ≐ lcmu (quo D (succ (two * r))) := by
  ipra_eval! [lcmLayersOddBody, lcmu, quo]

theorem lcmLayersEvenBody_at (D r : PTm n) :
    Γ ⊢[PRAAx] inst2 lcmLayersEvenBody r D ≐ lcmu (quo D (succ (succ (two * r)))) := by
  ipra_eval! [lcmLayersEvenBody, lcmu, quo]

theorem lcmLayers_zero (D : PTm n) : Γ ⊢[PRAAx] lcmLayers D zero ≐ one :=
  prod_zero lcmLayersBody D

theorem lcmLayers_succ (D r : PTm n) :
    Γ ⊢[PRAAx] lcmLayers D (succ r) ≐ lcmLayers D r * lcmu (quo D (succ r)) :=
  (prod_succ' lcmLayersBody r D).eqTrans (congrMul (.eqRefl _) (lcmLayersBody_at D r))

theorem lcmLayersOdd_zero (D : PTm n) : Γ ⊢[PRAAx] lcmLayersOdd D zero ≐ one :=
  prod_zero lcmLayersOddBody D

theorem lcmLayersOdd_succ (D r : PTm n) :
    Γ ⊢[PRAAx] lcmLayersOdd D (succ r) ≐ lcmLayersOdd D r * lcmu (quo D (succ (two * r))) :=
  (prod_succ' lcmLayersOddBody r D).eqTrans (congrMul (.eqRefl _) (lcmLayersOddBody_at D r))

theorem lcmLayersEven_zero (D : PTm n) : Γ ⊢[PRAAx] lcmLayersEven D zero ≐ one :=
  prod_zero lcmLayersEvenBody D

theorem lcmLayersEven_succ (D r : PTm n) :
    Γ ⊢[PRAAx] lcmLayersEven D (succ r) ≐
      lcmLayersEven D r * lcmu (quo D (succ (succ (two * r)))) :=
  (prod_succ' lcmLayersEvenBody r D).eqTrans (congrMul (.eqRefl _) (lcmLayersEvenBody_at D r))

theorem lcmLayers_pos (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayers D m ≐ succ (pred (lcmLayers D m)) := by
  ipra_induct m using [subst_lcmLayers]
  · exact Common.pos_of_one_le (le_congr (.eqRefl one) (lcmLayers_zero D).eqSymm (le_refl one))
  · ipra_step [ih] using [subst_lcmLayers]
    ipra_scope r _ Δ shifting [D]
    have hstep := pos_mul' ih (lcmu_pos (quo D' (succ r)))
    exact (lcmLayers_succ D' r).eqTrans (hstep.eqTrans (congrSucc (congrPred (lcmLayers_succ D' r).eqSymm)))

theorem lcmLayersOdd_pos (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayersOdd D m ≐ succ (pred (lcmLayersOdd D m)) := by
  ipra_induct m using [subst_lcmLayersOdd]
  · exact Common.pos_of_one_le (le_congr (.eqRefl one) (lcmLayersOdd_zero D).eqSymm (le_refl one))
  · ipra_step [ih] using [subst_lcmLayersOdd]
    ipra_scope r _ Δ shifting [D]
    have hstep := pos_mul' ih (lcmu_pos (quo D' (succ (two * r))))
    exact (lcmLayersOdd_succ D' r).eqTrans
      (hstep.eqTrans (congrSucc (congrPred (lcmLayersOdd_succ D' r).eqSymm)))

theorem lcmLayersEven_pos (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayersEven D m ≐ succ (pred (lcmLayersEven D m)) := by
  ipra_induct m using [subst_lcmLayersEven]
  · exact Common.pos_of_one_le (le_congr (.eqRefl one) (lcmLayersEven_zero D).eqSymm (le_refl one))
  · ipra_step [ih] using [subst_lcmLayersEven]
    ipra_scope r _ Δ shifting [D]
    have hstep := pos_mul' ih (lcmu_pos (quo D' (succ (succ (two * r)))))
    exact (lcmLayersEven_succ D' r).eqTrans
      (hstep.eqTrans (congrSucc (congrPred (lcmLayersEven_succ D' r).eqSymm)))

/-- Exact prime valuation: `v_q(lcmLayers D m) = layers q D m`. -/
theorem val_lcmLayers (D m q : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (lcmLayers D m) ≐ layers q D m := by
  ipra_induct m using [subst_lcmLayers, subst_val, subst_layers]
  · exact ((Mobius.congrVal (.eqRefl q) (lcmLayers_zero D)).eqTrans
      (ValuationMul.val_one (Mobius.prime_two hq))).eqTrans
      (sum_zero FactorialLcm.layerBody (pairT q D)).eqSymm
  · ipra_step [ih] using [subst_lcmLayers, subst_val, subst_layers]
    ipra_scope r _ Δ shifting [D, q]
    have hq' : Δ ⊢[PRAAx] prime q' := (Fermat.prime_shift hq).wk
    have hs := lcmLayers_succ (Γ := Δ) D' r
    exact (Mobius.congrVal (.eqRefl q') hs).eqTrans
      ((ValuationMul.val_mul hq' (lcmLayers_pos D' r) (lcmu_pos _)).eqTrans
        ((congrAdd ih (.eqRefl _)).eqTrans (layers_succ q' D' r).eqSymm))

/-- Exact parity splitting: `lcmLayers D (2m) = lcmLayersOdd D m · lcmLayersEven D m`. -/
theorem lcmLayers_two_mul_split (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayers D (two * m) ≐ lcmLayersOdd D m * lcmLayersEven D m := by
  ipra_induct m using [subst_lcmLayers, subst_lcmLayersOdd, subst_lcmLayersEven]
  · have h0 : Γ ⊢[PRAAx] two * (zero : PTm n) ≐ zero := mul_zero two
    exact ((congrAp2 (prodF lcmLayersBody) h0 (.eqRefl D)).eqTrans (lcmLayers_zero D)).eqTrans
      ((congrMul (lcmLayersOdd_zero D) (lcmLayersEven_zero D)).eqTrans (one_mul one)).eqSymm
  · ipra_step [ih] using [subst_lcmLayers, subst_lcmLayersOdd, subst_lcmLayersEven]
    ipra_scope r _ Δ shifting [D]
    have h2s : Δ ⊢[PRAAx] two * succ r ≐ succ (succ (two * r)) := by
      have h1 := succ_eq_add_one (Γ := Δ) r
      have h2 := succ_eq_add_one (Γ := Δ) (two * r)
      have h3 := succ_eq_add_one (Γ := Δ) (succ (two * r))
      exact (congrMul (.eqRefl two) h1).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] two * (r + one) ≐ two * r + one + one).eqTrans
          ((congrAdd h2.eqSymm (.eqRefl one)).eqTrans h3.eqSymm))
    have hl : Δ ⊢[PRAAx] lcmLayers D' (two * succ r) ≐
        (lcmLayers D' (two * r) * lcmu (quo D' (succ (two * r)))) *
          lcmu (quo D' (succ (succ (two * r)))) :=
      (congrAp2 (prodF lcmLayersBody) h2s (.eqRefl D')).eqTrans
        ((lcmLayers_succ D' (succ (two * r))).eqTrans
          (congrMul (lcmLayers_succ D' (two * r)) (.eqRefl _)))
    have hr : Δ ⊢[PRAAx] lcmLayersOdd D' (succ r) * lcmLayersEven D' (succ r) ≐
        (lcmLayersOdd D' r * lcmu (quo D' (succ (two * r)))) *
          (lcmLayersEven D' r * lcmu (quo D' (succ (succ (two * r))))) :=
      congrMul (lcmLayersOdd_succ D' r) (lcmLayersEven_succ D' r)
    have hrearr : Δ ⊢[PRAAx]
        (lcmLayersOdd D' r * lcmLayersEven D' r) * lcmu (quo D' (succ (two * r))) *
          lcmu (quo D' (succ (succ (two * r)))) ≐
        (lcmLayersOdd D' r * lcmu (quo D' (succ (two * r)))) *
          (lcmLayersEven D' r * lcmu (quo D' (succ (succ (two * r))))) := by
      ipra_ring
    exact hl.eqTrans ((congrMul (congrMul ih (.eqRefl _)) (.eqRefl _)).eqTrans
      (hrearr.eqTrans hr.eqSymm))

/-- Cancellation of a factor of `2` in a quotient: for `1 ≤ b`, `⌊2D / (2b)⌋ = ⌊D / b⌋`. -/
theorem quo_two_mul_cancel (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] quo (two * D) (two * b) ≐ quo D b := by
  have hb_pos := Common.pos_of_one_le hb
  have h2b_pos : Γ ⊢[PRAAx] two * b ≐ succ (pred (two * b)) :=
    Common.pos_of_one_le (by ipra_le sl hb + 𝔞 b)
  have hlo : Γ ⊢[PRAAx] le (quo D b) (quo (two * D) (two * b)) :=
    Division.le_quo_of_mul_le h2b_pos
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two (Division.mul_quo_le hb_pos)))
  have hD_lt : Γ ⊢[PRAAx] lt D (b * succ (quo D b)) :=
    Division.lt_mul_succ_quo hb_pos
  have h2D_lt : Γ ⊢[PRAAx] lt (two * D) ((two * b) * succ (quo D b)) :=
    le_trans (by ipra_le 1) (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two hD_lt))
  have hhi : Γ ⊢[PRAAx] le (quo (two * D) (two * b)) (quo D b) :=
    Order.le_of_lt_succ (Division.quo_lt_of_lt_mul h2b_pos h2D_lt)
  exact le_antisymm hhi hlo

/-- Exact identification of even-denominator layers:
`lcmLayersEven (4D) m = lcmLayers (2D) m`. -/
theorem lcmLayersEven_four_eq (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayersEven (num 4 * D) m ≐ lcmLayers (two * D) m := by
  ipra_induct m using [subst_lcmLayersEven, subst_lcmLayers]
  · exact (lcmLayersEven_zero _).eqTrans (lcmLayers_zero _).eqSymm
  · ipra_step [ih] using [subst_lcmLayersEven, subst_lcmLayers]
    ipra_scope r _ Δ shifting [D]
    have h4 : Δ ⊢[PRAAx] num 4 * D' ≐ two * (two * D') := by ipra_ring
    have hd : Δ ⊢[PRAAx] succ (succ (two * r)) ≐ two * succ r := by
      have h1 := succ_eq_add_one (Γ := Δ) r
      have h2 := succ_eq_add_one (Γ := Δ) (two * r)
      have h3 := succ_eq_add_one (Γ := Δ) (succ (two * r))
      exact h3.eqTrans ((congrAdd h2 (.eqRefl one)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] two * r + one + one ≐ two * (r + one)).eqTrans
          (congrMul (.eqRefl two) h1.eqSymm)))
    have hq : Δ ⊢[PRAAx] quo (num 4 * D') (succ (succ (two * r))) ≐ quo (two * D') (succ r) :=
      (congrAp2 quoF h4 hd).eqTrans (quo_two_mul_cancel (two * D') (succ r) (Common.one_le_succ r))
    exact (lcmLayersEven_succ (num 4 * D') r).eqTrans
      ((congrMul ih (congrLcmu hq)).eqTrans (lcmLayers_succ (two * D') r).eqSymm)

/-- Antitonicity of `quo` in a positive denominator: `1 ≤ a ≤ b → ⌊D / b⌋ ≤ ⌊D / a⌋`. -/
private theorem quo_anti (D a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (quo D b) (quo D a) := by
  have ha_pos := Common.pos_of_one_le ha
  have hb_pos := Common.pos_of_one_le (le_trans ha hab)
  exact Division.le_quo_of_mul_le ha_pos
    (le_trans (mul_le_mul_right _ hab) (Division.mul_quo_le hb_pos))

/-- Lower odd-to-even comparison: `lcmLayers (2D) m ∣ lcmLayersOdd (4D) m`. -/
theorem lcmLayers_dvd_odd (D m : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmLayers (two * D) m) (lcmLayersOdd (num 4 * D) m) := by
  ipra_induct m using [subst_lcmLayers, subst_lcmLayersOdd]
  · exact dvd_congr (lcmLayersOdd_zero _).eqSymm
      (dvd_congr_left (lcmLayers_zero _).eqSymm (dvd_refl one))
  · ipra_step [ih] using [subst_lcmLayers, subst_lcmLayersOdd]
    ipra_scope r _ Δ shifting [D]
    have h4 : Δ ⊢[PRAAx] num 4 * D' ≐ two * (two * D') := by ipra_ring
    have hd : Δ ⊢[PRAAx] succ (succ (two * r)) ≐ two * succ r := by
      have h1 := succ_eq_add_one (Γ := Δ) r
      have h2 := succ_eq_add_one (Γ := Δ) (two * r)
      have h3 := succ_eq_add_one (Γ := Δ) (succ (two * r))
      exact h3.eqTrans ((congrAdd h2 (.eqRefl one)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] two * r + one + one ≐ two * (r + one)).eqTrans
          (congrMul (.eqRefl two) h1.eqSymm)))
    have hq_eq : Δ ⊢[PRAAx] quo (two * D') (succ r) ≐ quo (num 4 * D') (succ (succ (two * r))) :=
      ((congrAp2 quoF h4 hd).eqTrans
        (quo_two_mul_cancel (two * D') (succ r) (Common.one_le_succ r))).eqSymm
    have hq_le : Δ ⊢[PRAAx] le (quo (two * D') (succ r)) (quo (num 4 * D') (succ (two * r))) :=
      le_congr hq_eq.eqSymm (.eqRefl _)
        (quo_anti (num 4 * D') (succ (two * r)) (succ (succ (two * r)))
          (Common.one_le_succ _) (le_succ_self _))
    exact dvd_congr (lcmLayersOdd_succ (num 4 * D') r).eqSymm
      (dvd_congr_left (lcmLayers_succ (two * D') r).eqSymm
        (dvd_mul_congr ih (lcmu_dvd_lcmu_of_le hq_le)))

/-- Telescoping odd-to-even upper bound:
`lcmLayersOdd (4D) (r + 1) ∣ lcmu (4D) · lcmLayers (2D) r`. -/
theorem lcmLayersOdd_succ_dvd_lead_mul (D r : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmLayersOdd (num 4 * D) (succ r)) (lcmu (num 4 * D) * lcmLayers (two * D) r) := by
  ipra_induct r using [subst_lcmLayersOdd, subst_lcmLayers]
  · have hq1 : Γ ⊢[PRAAx] quo (num 4 * D) (succ (two * zero)) ≐ num 4 * D :=
      (congrAp2 quoF (.eqRefl _) (congrSucc (mul_zero two))).eqTrans (quo_one_eq (num 4 * D))
    have h1 : Γ ⊢[PRAAx] lcmLayersOdd (num 4 * D) (succ zero) ≐ lcmu (num 4 * D) :=
      (lcmLayersOdd_succ (num 4 * D) zero).eqTrans
        ((congrMul (lcmLayersOdd_zero _) (congrLcmu hq1)).eqTrans (one_mul _))
    have h2 : Γ ⊢[PRAAx] lcmu (num 4 * D) * lcmLayers (two * D) zero ≐ lcmu (num 4 * D) :=
      (congrMul (.eqRefl _) (lcmLayers_zero _)).eqTrans (Common.mul_one_right _)
    exact dvd_of_eq' (h1.eqTrans h2.eqSymm)
  · ipra_step [ih] using [subst_lcmLayersOdd, subst_lcmLayers]
    ipra_scope j _ Δ shifting [D]
    have h4 : Δ ⊢[PRAAx] num 4 * D' ≐ two * (two * D') := by ipra_ring
    have hd : Δ ⊢[PRAAx] succ (succ (two * j)) ≐ two * succ j := by
      have h1 := succ_eq_add_one (Γ := Δ) j
      have h2 := succ_eq_add_one (Γ := Δ) (two * j)
      have h3 := succ_eq_add_one (Γ := Δ) (succ (two * j))
      exact h3.eqTrans ((congrAdd h2 (.eqRefl one)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] two * j + one + one ≐ two * (j + one)).eqTrans
          (congrMul (.eqRefl two) h1.eqSymm)))
    have h2s : Δ ⊢[PRAAx] two * succ j ≐ succ (succ (two * j)) := hd.eqSymm
    have hq_eq : Δ ⊢[PRAAx] quo (num 4 * D') (succ (succ (two * j))) ≐ quo (two * D') (succ j) :=
      (congrAp2 quoF h4 hd).eqTrans (quo_two_mul_cancel (two * D') (succ j) (Common.one_le_succ j))
    have hq_le : Δ ⊢[PRAAx]
        le (quo (num 4 * D') (succ (two * succ j))) (quo (two * D') (succ j)) :=
      le_congr
        (congrAp2 quoF (.eqRefl _) (congrSucc h2s).eqSymm)
        hq_eq
        (quo_anti (num 4 * D') (succ (succ (two * j))) (succ (succ (succ (two * j))))
          (Common.one_le_succ _) (le_succ_self _))
    exact dvd_congr
      ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (lcmLayers_succ (two * D') j).eqSymm))
      (dvd_congr_left (lcmLayersOdd_succ (num 4 * D') (succ j)).eqSymm
        (dvd_mul_congr ih (lcmu_dvd_lcmu_of_le hq_le)))

/-- **Telescoping doubling lower bound**:
`lcmLayers (2D) m ^ 2 ∣ lcmLayers (4D) (2m)`. -/
theorem lcmLayers_doubling_dvd_lower (D m : PTm n) :
    Γ ⊢[PRAAx] dvd (pw (lcmLayers (two * D) m) two) (lcmLayers (num 4 * D) (two * m)) := by
  have hsq : Γ ⊢[PRAAx] pw (lcmLayers (two * D) m) two ≐
      lcmLayers (two * D) m * lcmLayers (two * D) m :=
    (pw_succ _ one).eqTrans (congrMul (pw_one _) (.eqRefl _))
  have hr : Γ ⊢[PRAAx] lcmLayers (num 4 * D) (two * m) ≐
      lcmLayersOdd (num 4 * D) m * lcmLayers (two * D) m :=
    (lcmLayers_two_mul_split (num 4 * D) m).eqTrans
      (congrMul (.eqRefl _) (lcmLayersEven_four_eq D m))
  exact dvd_congr hr.eqSymm
    (dvd_congr_left hsq.eqSymm (dvd_mul_congr (lcmLayers_dvd_odd D m) (dvd_refl _)))

/-- **Telescoping doubling upper bound**:
`lcmLayers (4D) (2m) ∣ lcmu (4D) · lcmLayers (2D) m ^ 2`. -/
theorem lcmLayers_doubling_dvd_upper (D m : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmLayers (num 4 * D) (two * m))
      (lcmu (num 4 * D) * pw (lcmLayers (two * D) m) two) := by
  have hodd : Γ ⊢[PRAAx] dvd (lcmLayersOdd (num 4 * D) m)
      (lcmu (num 4 * D) * lcmLayers (two * D) m) := by
    ipra_cases (zero_or_succ m) as [hz, hs]
    · exact dvd_congr_left
        ((congrAp2 (prodF lcmLayersOddBody) hz (.eqRefl _)).eqTrans (lcmLayersOdd_zero _)).eqSymm
        (dvd_one_left' _)
    · have h1 := lcmLayersOdd_succ_dvd_lead_mul (Γ := (m ≐ succ (pred m)) :: Γ) D (pred m)
      have h2 : (m ≐ succ (pred m)) :: Γ ⊢[PRAAx]
          dvd (lcmLayers (two * D) (pred m)) (lcmLayers (two * D) m) :=
        dvd_congr
          ((lcmLayers_succ (two * D) (pred m)).eqSymm.eqTrans
            (congrAp2 (prodF lcmLayersBody) hs.eqSymm (.eqRefl _)))
          (dvd_of_multiple (.eqRefl _))
      exact dvd_congr_left (congrAp2 (prodF lcmLayersOddBody) hs (.eqRefl _)).eqSymm
        (dvd_trans_all h1 (dvd_mul_congr (dvd_refl _) h2))
  have hl : Γ ⊢[PRAAx] lcmLayers (num 4 * D) (two * m) ≐
      lcmLayersOdd (num 4 * D) m * lcmLayers (two * D) m :=
    (lcmLayers_two_mul_split (num 4 * D) m).eqTrans
      (congrMul (.eqRefl _) (lcmLayersEven_four_eq D m))
  have hr : Γ ⊢[PRAAx] (lcmu (num 4 * D) * lcmLayers (two * D) m) * lcmLayers (two * D) m ≐
      lcmu (num 4 * D) * pw (lcmLayers (two * D) m) two :=
    (mul_assoc _ _ _).eqTrans
      (congrMul (.eqRefl _) ((pw_succ _ one).eqTrans (congrMul (pw_one _) (.eqRefl _))).eqSymm)
  exact dvd_congr hr (dvd_congr_left hl.eqSymm (dvd_mul_congr hodd (dvd_refl _)))

/-- Order lower bound from `lcmLayers_doubling_dvd_lower`. -/
theorem lcmLayers_doubling_le_lower (D m : PTm n) :
    Γ ⊢[PRAAx] le (pw (lcmLayers (two * D) m) two) (lcmLayers (num 4 * D) (two * m)) :=
  dvd_le_of_pos (lcmLayers_doubling_dvd_lower D m) (lcmLayers_pos (num 4 * D) (two * m))

/-- Order upper bound from `lcmLayers_doubling_dvd_upper`. -/
theorem lcmLayers_doubling_le_upper (D m : PTm n) :
    Γ ⊢[PRAAx] le (lcmLayers (num 4 * D) (two * m))
      (lcmu (num 4 * D) * pw (lcmLayers (two * D) m) two) :=
  dvd_le_of_pos (lcmLayers_doubling_dvd_upper D m)
    (pos_mul' (lcmu_pos (num 4 * D)) (Valuation.pw_pos' (lcmLayers_pos (two * D) m) two))

end LeanProofs.IPRA.AnalyticNumberTheory.LcmDoubling
