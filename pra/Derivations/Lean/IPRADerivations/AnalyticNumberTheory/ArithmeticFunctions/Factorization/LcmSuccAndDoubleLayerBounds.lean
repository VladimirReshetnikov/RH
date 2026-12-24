import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LcmDoubling

/-!
# Successor bounds for `lcmu` and doubling sandwiches for `lcmLayers`

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` and
`Riemann/` (zero `GRH/` and zero `Riemann/` imports).

1. **Successor growth of `lcmu`**:
   - `lcmu_succ_dvd_mul`: `lcmu (N + 1) ∣ lcmu N · (N + 1)`
   - `lcmu_succ_le_mul`: `lcmu (N + 1) ≤ lcmu N · (N + 1)`
2. **Quotient doubling brackets** (for `1 ≤ b`):
   - `quo_two_mul_lower`: `2 · ⌊D / b⌋ ≤ ⌊2D / b⌋`
   - `quo_two_mul_upper`: `⌊2D / b⌋ ≤ 2 · ⌊D / b⌋ + 1`
3. **Layer-by-layer `lcmu` doubling via `BinomialLcm.Pw`**:
   - `lcmu_quo_two_mul_dvd_lower` / `lcmu_quo_two_mul_le_lower`:
     `lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) ∣ lcmu(⌊2D/b⌋)` and `≤`
   - `lcmu_quo_two_mul_dvd_upper` / `lcmu_quo_two_mul_le_upper`:
     `lcmu(⌊2D/b⌋) ∣ lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) · (2⌊D/b⌋ + 1)` and
     `lcmu(⌊2D/b⌋) ≤ lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) · (2D + 1)`
4. **Full `lcmLayers` doubling sandwich**:
   For `pwLayers D m := ∏_{r < m} Pw(⌊D / (r + 1)⌋)`:
   - `pwLayers_zero`, `pwLayers_succ`, `pwLayers_pos`
   - `lcmLayers_two_mul_D_dvd_lower` / `lcmLayers_two_mul_D_le_lower`:
     `lcmLayers D m · pwLayers D m ∣ lcmLayers (2D) m` and `≤`
   - `lcmLayers_two_mul_D_le_upper`:
     `lcmLayers (2D) m ≤ lcmLayers D m · pwLayers D m · (2D + 1)^m`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LcmDoubling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (cB Pw PE_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu lcmu_pos lcmu_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pos_mul_aux {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  Combinatorics.Binomial.pos_mul ha hb

private theorem quo_le_self (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (quo D b) D := by
  have hb_pos := Common.pos_of_one_le hb
  exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo D b) hb))
    (Division.mul_quo_le (x := D) hb_pos)

private theorem dvd_mul_pair' {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] dvd a b) (h2 : Γ ⊢[PRAAx] dvd c d) :
    Γ ⊢[PRAAx] dvd (a * c) (b * d) :=
  dvd_mul_pair h1 h2

-- ============================================================================
-- Section 1: Successor divisibility and order bounds for lcmu
-- ============================================================================

/-- `lcmu (N + 1) ∣ lcmu N · (N + 1)`. -/
theorem lcmu_succ_dvd_mul (N : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmu (succ N)) (lcmu N * succ N) := by
  have hprod := TotientCorollaries.product_div_gcd (Γ := Γ) (N := succ N) (lcmu_pos (Γ := Γ) N)
  have heq : Γ ⊢[PRAAx] lcmu N * succ N ≐ lcmu (succ N) * gcd (lcmu N) (succ N) :=
    hprod.eqTrans ((mul_comm _ _).eqTrans (congrMul (lcmu_succ N).eqSymm (.eqRefl _)))
  exact dvd_of_multiple heq

/-- `lcmu (N + 1) ≤ lcmu N · (N + 1)`. -/
theorem lcmu_succ_le_mul (N : PTm n) :
    Γ ⊢[PRAAx] le (lcmu (succ N)) (lcmu N * succ N) :=
  dvd_le_of_pos (lcmu_succ_dvd_mul N) (pos_mul_aux (lcmu_pos N) (Common.succ_pos N))

-- ============================================================================
-- Section 2: Quotient doubling brackets
-- ============================================================================

/-- For `1 ≤ b`, `2 · ⌊D / b⌋ ≤ ⌊2D / b⌋`. -/
theorem quo_two_mul_lower (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (two * quo D b) (quo (two * D) b) := by
  have hb_pos := Common.pos_of_one_le hb
  exact Division.le_quo_of_mul_le hb_pos
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two (Division.mul_quo_le hb_pos)))

/-- For `1 ≤ b`, `⌊2D / b⌋ ≤ 2 · ⌊D / b⌋ + 1`. -/
theorem quo_two_mul_upper (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (quo (two * D) b) (succ (two * quo D b)) := by
  have hb_pos := Common.pos_of_one_le hb
  have hD_lt : Γ ⊢[PRAAx] lt D (b * succ (quo D b)) :=
    Division.lt_mul_succ_quo hb_pos
  have h2D_lt : Γ ⊢[PRAAx] lt (two * D) (b * succ (succ (two * quo D b))) := by
    have hmul : Γ ⊢[PRAAx] le (two * succ D) (two * (b * succ (quo D b))) :=
      mul_le_mul_left two hD_lt
    have hsD : Γ ⊢[PRAAx] le (succ (two * D)) (two * succ D) := by
      have h1 := succ_eq_add_one (Γ := Γ) D
      have h2 := succ_eq_add_one (Γ := Γ) (two * D)
      have hring : Γ ⊢[PRAAx] two * D + one + one ≐ two * (D + one) := by ipra_ring
      have hr : Γ ⊢[PRAAx] two * (D + one) ≐ two * succ D := congrMul (.eqRefl two) h1.eqSymm
      have hstep : Γ ⊢[PRAAx] le (two * D + one) (two * D + one + one) :=
        le_add_right (two * D + one) one
      exact le_congr h2.eqSymm (hring.eqTrans hr) hstep
    have hR : Γ ⊢[PRAAx] two * (b * succ (quo D b)) ≐ b * succ (succ (two * quo D b)) := by
      have h1 := succ_eq_add_one (Γ := Γ) (quo D b)
      have h2 := succ_eq_add_one (Γ := Γ) (two * quo D b)
      have h3 := succ_eq_add_one (Γ := Γ) (succ (two * quo D b))
      exact (congrMul (.eqRefl two) (congrMul (.eqRefl b) h1)).eqTrans
        ((by ipra_ring : Γ ⊢[PRAAx] two * (b * (quo D b + one)) ≐ b * (two * quo D b + one + one)).eqTrans
          (congrMul (.eqRefl b) ((congrAdd h2.eqSymm (.eqRefl one)).eqTrans h3.eqSymm)))
    exact le_trans hsD (le_congr (.eqRefl _) hR hmul)
  exact Order.le_of_lt_succ (Division.quo_lt_of_lt_mul hb_pos h2D_lt)

-- ============================================================================
-- Section 3: Layer-by-layer lcmu doubling via BinomialLcm.Pw
-- ============================================================================

/-- For `1 ≤ b`, `lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) ∣ lcmu(⌊2D/b⌋)`. -/
theorem lcmu_quo_two_mul_dvd_lower (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] dvd (lcmu (quo D b) * Pw (quo D b)) (lcmu (quo (two * D) b)) :=
  dvd_congr_left (lcmu_two_mul_eq (quo D b)) (lcmu_dvd_lcmu_of_le (quo_two_mul_lower D b hb))

/-- For `1 ≤ b`, `lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) ≤ lcmu(⌊2D/b⌋)`. -/
theorem lcmu_quo_two_mul_le_lower (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (lcmu (quo D b) * Pw (quo D b)) (lcmu (quo (two * D) b)) :=
  dvd_le_of_pos (lcmu_quo_two_mul_dvd_lower D b hb) (lcmu_pos (quo (two * D) b))

/-- For `1 ≤ b`, `lcmu(⌊2D/b⌋) ∣ lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) · (2·⌊D/b⌋ + 1)`. -/
theorem lcmu_quo_two_mul_dvd_upper (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] dvd (lcmu (quo (two * D) b))
      (lcmu (quo D b) * Pw (quo D b) * succ (two * quo D b)) := by
  have h1 := lcmu_dvd_lcmu_of_le (quo_two_mul_upper D b hb)
  have h2 := dvd_congr (congrMul (lcmu_two_mul_eq (Γ := Γ) (quo D b)) (.eqRefl _))
    (lcmu_succ_dvd_mul (Γ := Γ) (two * quo D b))
  exact dvd_trans_all h1 h2

/-- For `1 ≤ b`, `lcmu(⌊2D/b⌋) ≤ lcmu(⌊D/b⌋) · Pw(⌊D/b⌋) · (2D + 1)`. -/
theorem lcmu_quo_two_mul_le_upper (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (lcmu (quo (two * D) b))
      (lcmu (quo D b) * Pw (quo D b) * succ (two * D)) := by
  have hpos : Γ ⊢[PRAAx] lcmu (quo D b) * Pw (quo D b) * succ (two * quo D b) ≐
      succ (pred (lcmu (quo D b) * Pw (quo D b) * succ (two * quo D b))) :=
    pos_mul_aux (pos_mul_aux (lcmu_pos (quo D b)) (PE_pos cB (succ (two * quo D b)) (quo D b)))
      (Common.succ_pos _)
  have hle1 := dvd_le_of_pos (lcmu_quo_two_mul_dvd_upper D b hb) hpos
  have hmono : Γ ⊢[PRAAx] le (succ (two * quo D b)) (succ (two * D)) :=
    Order.succ_le_succ (mul_le_mul_left two (quo_le_self D b hb))
  exact le_trans hle1 (mul_le_mul_left _ hmono)

-- ============================================================================
-- Section 4: Full lcmLayers doubling sandwich
-- ============================================================================

/-- Body of `∏_{r < m} Pw(⌊D / (r + 1)⌋)`. -/
def pwLayersBody : PTm 2 := Pw (quo (var 1) (succ (var 0)))

/-- Layer product of dyadic LCM increments `∏_{r < m} Pw(⌊D / (r + 1)⌋)`. -/
def pwLayers (D m : PTm n) : PTm n := ap2 (prodF pwLayersBody) m D

ipra_subst pwLayers

theorem pwLayersBody_at (D r : PTm n) :
    Γ ⊢[PRAAx] inst2 pwLayersBody r D ≐ Pw (quo D (succ r)) := by
  ipra_eval! [pwLayersBody, Pw, cB, quo]

theorem pwLayers_zero (D : PTm n) : Γ ⊢[PRAAx] pwLayers D zero ≐ one :=
  prod_zero pwLayersBody D

theorem pwLayers_succ (D r : PTm n) :
    Γ ⊢[PRAAx] pwLayers D (succ r) ≐ pwLayers D r * Pw (quo D (succ r)) :=
  (prod_succ' pwLayersBody r D).eqTrans (congrMul (.eqRefl _) (pwLayersBody_at D r))

theorem pwLayers_pos (D m : PTm n) :
    Γ ⊢[PRAAx] pwLayers D m ≐ succ (pred (pwLayers D m)) := by
  ipra_induct m using [subst_pwLayers]
  · exact Common.pos_of_one_le (le_congr (.eqRefl one) (pwLayers_zero D).eqSymm (le_refl one))
  · ipra_step [ih] using [subst_pwLayers]
    ipra_scope r _ Δ shifting [D]
    have hstep := pos_mul_aux ih (PE_pos cB (succ (two * quo D' (succ r))) (quo D' (succ r)))
    exact (pwLayers_succ D' r).eqTrans
      (hstep.eqTrans (congrSucc (congrPred (pwLayers_succ D' r).eqSymm)))

/-- Lower divisibility bound for doubling `D` in `lcmLayers`:
`lcmLayers D m · pwLayers D m ∣ lcmLayers (2D) m`. -/
theorem lcmLayers_two_mul_D_dvd_lower (D m : PTm n) :
    Γ ⊢[PRAAx] dvd (lcmLayers D m * pwLayers D m) (lcmLayers (two * D) m) := by
  ipra_induct m using [subst_lcmLayers, subst_pwLayers]
  · have hl : Γ ⊢[PRAAx] lcmLayers D zero * pwLayers D zero ≐ one :=
      (congrMul (lcmLayers_zero D) (pwLayers_zero D)).eqTrans (one_mul one)
    exact dvd_congr (lcmLayers_zero (two * D)).eqSymm (dvd_congr_left hl.eqSymm (dvd_refl one))
  · ipra_step [ih] using [subst_lcmLayers, subst_pwLayers]
    ipra_scope r _ Δ shifting [D]
    have hl : Δ ⊢[PRAAx]
        (lcmLayers D' r * pwLayers D' r) * (lcmu (quo D' (succ r)) * Pw (quo D' (succ r))) ≐
        lcmLayers D' (succ r) * pwLayers D' (succ r) := by
      have hrearr : Δ ⊢[PRAAx]
          (lcmLayers D' r * pwLayers D' r) * (lcmu (quo D' (succ r)) * Pw (quo D' (succ r))) ≐
          (lcmLayers D' r * lcmu (quo D' (succ r))) * (pwLayers D' r * Pw (quo D' (succ r))) := by
        ipra_ring
      exact hrearr.eqTrans (congrMul (lcmLayers_succ D' r).eqSymm (pwLayers_succ D' r).eqSymm)
    have hr : Δ ⊢[PRAAx] lcmLayers (two * D') r * lcmu (quo (two * D') (succ r)) ≐
        lcmLayers (two * D') (succ r) :=
      (lcmLayers_succ (Γ := Δ) (two * D') r).eqSymm
    have hstep := dvd_mul_pair' ih (lcmu_quo_two_mul_dvd_lower D' (succ r) (Common.one_le_succ r))
    exact dvd_congr hr (dvd_congr_left hl hstep)

/-- Order lower bound: `lcmLayers D m · pwLayers D m ≤ lcmLayers (2D) m`. -/
theorem lcmLayers_two_mul_D_le_lower (D m : PTm n) :
    Γ ⊢[PRAAx] le (lcmLayers D m * pwLayers D m) (lcmLayers (two * D) m) :=
  dvd_le_of_pos (lcmLayers_two_mul_D_dvd_lower D m) (lcmLayers_pos (two * D) m)

/-- Order upper bound:
`lcmLayers (2D) m ≤ lcmLayers D m · pwLayers D m · (2D + 1)^m`. -/
theorem lcmLayers_two_mul_D_le_upper (D m : PTm n) :
    Γ ⊢[PRAAx] le (lcmLayers (two * D) m)
      (lcmLayers D m * pwLayers D m * pw (succ (two * D)) m) := by
  ipra_induct m using [subst_lcmLayers, subst_pwLayers]
  · have hl : Γ ⊢[PRAAx] lcmLayers (two * D) zero ≐ one := lcmLayers_zero (two * D)
    have hr : Γ ⊢[PRAAx]
        lcmLayers D zero * pwLayers D zero * pw (succ (two * D)) zero ≐ one :=
      (congrMul (congrMul (lcmLayers_zero D) (pwLayers_zero D)) (pw_zero _)).eqTrans
        ((congrMul (one_mul one) (.eqRefl one)).eqTrans (one_mul one))
    exact le_congr hl.eqSymm hr.eqSymm (le_refl one)
  · ipra_step [ih] using [subst_lcmLayers, subst_pwLayers]
    ipra_scope r _ Δ shifting [D]
    have hfac := lcmu_quo_two_mul_le_upper (Γ := Δ) D' (succ r) (Common.one_le_succ (Γ := Δ) r)
    have hmul := Common.mul_le_mul ih hfac
    have hl : Δ ⊢[PRAAx] lcmLayers (two * D') r * lcmu (quo (two * D') (succ r)) ≐
        lcmLayers (two * D') (succ r) :=
      (lcmLayers_succ (Γ := Δ) (two * D') r).eqSymm
    have hr : Δ ⊢[PRAAx]
        (lcmLayers D' r * pwLayers D' r * pw (succ (two * D')) r) *
          (lcmu (quo D' (succ r)) * Pw (quo D' (succ r)) * succ (two * D')) ≐
        lcmLayers D' (succ r) * pwLayers D' (succ r) * pw (succ (two * D')) (succ r) := by
      have hrearr : Δ ⊢[PRAAx]
          (lcmLayers D' r * pwLayers D' r * pw (succ (two * D')) r) *
            (lcmu (quo D' (succ r)) * Pw (quo D' (succ r)) * succ (two * D')) ≐
          (lcmLayers D' r * lcmu (quo D' (succ r))) *
            (pwLayers D' r * Pw (quo D' (succ r))) *
            (pw (succ (two * D')) r * succ (two * D')) := by
        ipra_ring
      exact hrearr.eqTrans
        (congrMul (congrMul (lcmLayers_succ D' r).eqSymm (pwLayers_succ D' r).eqSymm)
          (pw_succ (succ (two * D')) r).eqSymm)
    exact le_congr hl hr hmul

end LeanProofs.IPRA.AnalyticNumberTheory.LcmDoubling
