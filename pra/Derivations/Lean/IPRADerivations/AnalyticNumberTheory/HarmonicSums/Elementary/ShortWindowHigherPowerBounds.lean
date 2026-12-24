import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.WeightedReciprocalWindowCriteria

/-!
# Short-Window Higher-Power Bounds for Reciprocal Windows

Improves `ReciprocalWindowPowers.square_sum_le` (`≤ 2 m Y`) to a sharp
width-sensitive bound:

`∑_{i < N} width X Y ((i + 1)²) ≤ isqrt Y · (Y ∸ X)`

for all `1 ≤ X` and all `Y, N` (requiring no auxiliary rank parameter `m`).
On a short window `(X, X + H)` of width `H = √X`, this tightens the
higher-power cost from `O(X^{3/2} log X)` to `O(H √X log X) = O(X log X)`:

- `width_le_monus`: `width X Y j ≤ Y ∸ X` for `1 ≤ X`.
- `short_square_sum_upto_isqrt`: `∑_{i < K} width X Y ((i + 1)²) ≤ isqrt Y · (Y ∸ X)` for `K ≤ isqrt Y`.
- `short_square_sum_le`: `∑_{i < N} width X Y ((i + 1)²) ≤ isqrt Y · (Y ∸ X)` for all `N`.
- `short_product_le`: `∏_{i < N} f(i, z) ≤ Y^{W · (isqrt Y · (Y ∸ X))}`.
- `weighted_short_higher_cost_le_cap`: `Q_higher(w, X, Y, z) ≤ Y^{W · (isqrt Y · (Y ∸ X))}` for any weight cap `W`.
- `weighted_short_higher_cost_le`: specializes to `W = 2 φ`.
- `unweighted_short_higher_cost_le`: specializes to `w ≡ 1`, `W = 1`.
- `weighted_short_class_le_prime_mul_cost`: `Q_full(w, X, Y, z) ≤ Q_prime(w, X, Y, z) · Y^{W · (isqrt Y · (Y ∸ X))}`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every reciprocal-window multiplicity is at most the window width `Y ∸ X`. -/
theorem width_le_monus (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (width X Y j) (monus Y X) := by
  unfold width
  have hmax : Γ ⊢[PRAAx] le X (maxT X j) := le_maxT_l X j
  have hpos : Γ ⊢[PRAAx] maxT X j ≐ succ (pred (maxT X j)) :=
    Common.pos_of_one_le (le_trans hx hmax)
  have hquo : Γ ⊢[PRAAx] le (quo (X * Y) (maxT X j)) Y :=
    Common.mul_cancel_le hx (le_trans (mul_le_mul_right _ hmax) (Division.mul_quo_le hpos))
  ipra_cases (le_total X (quo (X * Y) (maxT X j))) as [geX, ltX] with [hquo]
  · exact le_of_add_le_add_right (c := X)
      (le_congr ((eq_add_of_le geX).eqTrans (add_comm X _))
        ((eq_add_of_le (le_trans geX hquo)).eqTrans (add_comm X _)) hquo)
  · exact le_congr ltX.eqSymm (.eqRefl _) (zero_le _)

/-- Sum of widths at squares up to `K ≤ isqrt Y` is bounded by `isqrt Y · (Y ∸ X)`. -/
theorem short_square_sum_upto_isqrt (X Y K : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le K (isqrt Y)) :
    Γ ⊢[PRAAx] le (ap2 (sumF squareBody) K (pairT X Y)) (isqrt Y * monus Y X) := by
  have hsum : Γ ⊢[PRAAx] le (ap2 (sumF squareBody) K (pairT X Y)) (K * monus Y X) := by
    refine sum_le_uniform_bound squareBody (x := pairT X Y) (N := K) (L := monus Y X) ?_
    ipra_enter [_hi] with [hx] using [subst_pairT]
    ipra_scope i _ Δ shifting [X, Y]
    exact le_congr (square_at (Γ := Δ) X' Y' i).eqSymm (.eqRefl _)
      (width_le_monus X' Y' (succ i * succ i) hx)
  exact le_trans hsum (mul_le_mul_right (monus Y X) hK)

/-- Sharp width-sensitive square sum bound (valid for all `N` and requiring no rank `m`):
`∑_{i < N} width X Y ((i + 1)²) ≤ isqrt Y · (Y ∸ X)`. -/
theorem short_square_sum_le (X Y N : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (ap2 (sumF squareBody) N (pairT X Y)) (isqrt Y * monus Y X) := by
  ipra_cases (le_total N (isqrt Y)) as [small, large] with [hx]
  · exact short_square_sum_upto_isqrt X Y N hx small
  · have hcut : (le (isqrt Y) N :: Γ) ⊢[PRAAx]
        ap2 (sumF squareBody) N (pairT X Y) ≐
          ap2 (sumF squareBody) (isqrt Y) (pairT X Y) := by
      refine sum_cut_at squareBody (x := pairT X Y) large ?_
      ipra_enter [] with [hx] using [subst_pairT]
      ipra_scope i _ Δ shifting [X, Y]
      let j := isqrt Y' + i
      have hge1 : Δ ⊢[PRAAx] le (isqrt Y' + one) (succ j) := by
        ipra_le [j] 𝔞 i
      have hsq : Δ ⊢[PRAAx] le ((isqrt Y' + one) * (isqrt Y' + one)) (succ j * succ j) :=
        Common.mul_le_mul hge1 hge1
      have hY_le : Δ ⊢[PRAAx] le Y' (succ j * succ j) :=
        le_trans (le_of_lt (lt_isqrt_succ_sq Y')) hsq
      exact (square_at (Γ := Δ) X' Y' j).eqTrans (width_zero X' Y' (succ j * succ j) hx hY_le)
    exact le_congr hcut.eqSymm (.eqRefl _)
      (short_square_sum_upto_isqrt X Y (isqrt Y) hx (le_refl _))

/-- Multiply local higher-power bounds at bases `1, …, N` with the sharp short-window cap. -/
theorem short_product_le (f : PTm 2) (z X Y W N : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hy : Γ ⊢[PRAAx] le one Y)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift z))
        (pw (pw (Syn.shift Y) (Syn.shift W))
          (width (Syn.shift X) (Syn.shift Y) (succ (var 0) * succ (var 0)))))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N z) (pw Y (W * (isqrt Y * monus Y X))) := by
  have prod := prod_pow_le_bound (Γ := Γ) f one squareBody z z (pairT X Y) (pw Y W) one N (by
    ipra_enter [hi] using [one, pw, subst_ap2, subst_pairT, PTm.subst_succ, PTm.subst_zero]
    ipra_scope i _ Δ shifting [X, Y, W, z]
    have unit : Δ ⊢[PRAAx] pw (inst2 (one : PTm 2) i z') one ≐ one := by
      simpa [inst2] using (pw_one (Γ := Δ) (one : PTm (n + 1)))
    have e := congrAp2 powF (square_at (Γ := Δ) X' Y' i) (.eqRefl (pw Y' W'))
    exact le_congr (pw_one _).eqSymm ((congrMul unit e).eqTrans (one_mul _)).eqSymm
      (rows.allOpen.wk.impE hi))
  have paid := le_congr (pw_one _) ((congrMul ((pw_one _).eqTrans (prod_one N z))
    (.eqRefl _)).eqTrans (one_mul _)) prod
  exact le_trans paid (le_congr (.eqRefl _) (pw_pow Y W _)
    (pw_le_pw_exp (pw_one_le hy W) (short_square_sum_le X Y N hx)))

/-- Sharp short-window higher-power cost bound for any weight program bounded by `W` on `i < Y`:
`Q_higher(w, X, Y, z) ≤ Y^{W · (isqrt Y · (Y ∸ X))}` for `1 ≤ X ≤ Y`. -/
theorem weighted_short_higher_cost_le_cap (w : PTm 2) (X Y z W : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 w (var 0) (Syn.shift z)) (Syn.shift W))) :
    Γ ⊢[PRAAx] le (projectedProduct w higherOnlyProfile X Y z)
                  (pw Y (W * (isqrt Y * monus Y X))) := by
  have hy := le_trans hx hxy
  refine short_product_le (projectedRow w higherOnlyProfile)
    (pairT z (pairT X Y)) X Y W Y hx hy ?_
  ipra_enter [hi] with [hx, hy] using [subst_pairT, one, PTm.subst_succ, PTm.subst_zero]
  ipra_scope i _ Δ shifting [X, Y, z, W]
  let p := succ i
  have hrow := projected_row_at (Γ := Δ) w higherOnlyProfile i z' (pairT X' Y')
  have hprof := higher_only_profile_at (Γ := Δ) X' Y' p
  have hwi : Δ ⊢[PRAAx] le (inst2 w i z') W' := hw.allOpen.wk.impE hi
  have hwt : Δ ⊢[PRAAx] le (isP p * (inst2 w i z' * higher X' Y' p Y'))
      (W' * higher X' Y' p Y') := by
    refine le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right (higher X' Y' p Y') ?_)
    ipra_cases (isP_01 p) as [off, on] with [hwi]
    · exact le_congr (mul_eq_zero_of_left off).eqSymm (.eqRefl _) (zero_le _)
    · exact le_congr ((congrMul on (.eqRefl _)).eqTrans (one_mul _)).eqSymm (.eqRefl _) hwi
  exact le_congr
    (hrow.eqTrans (congrAp2 powF (congrMul (.eqRefl _) (congrMul (.eqRefl _) hprof)) (.eqRefl p))).eqSymm
    (.eqRefl _)
    (weighted_power_le X' Y' p Y' W' _ hx hy (Common.one_le_succ i) hwt)

/-- Sharp short-window higher-power cost bound for weight cap `2 φ`:
`Q_higher(w, X, Y, z) ≤ Y^{2 φ · (isqrt Y · (Y ∸ X))}` for `1 ≤ X ≤ Y`. -/
theorem weighted_short_higher_cost_le (w : PTm 2) (X Y z φ : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 w (var 0) (Syn.shift z)) (two * Syn.shift φ))) :
    Γ ⊢[PRAAx] le (projectedProduct w higherOnlyProfile X Y z)
                  (pw Y ((two * φ) * (isqrt Y * monus Y X))) :=
  weighted_short_higher_cost_le_cap w X Y z (two * φ) hx hxy (by
    simpa only [Syn.shift, PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero] using hw)

/-- Unweighted short-window higher-power cost bound (`w ≡ 1`, `W = 1`):
`Q_higher(1, X, Y, z) ≤ Y^{isqrt Y · (Y ∸ X)}` for `1 ≤ X ≤ Y`. -/
theorem unweighted_short_higher_cost_le (X Y z : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] le (projectedProduct (one : PTm 2) higherOnlyProfile X Y z)
                  (pw Y (isqrt Y * monus Y X)) := by
  have hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 (one : PTm 2) (var 0) (Syn.shift z)) (Syn.shift (one : PTm n))) := by
    refine .allI (.impI ?_)
    have heq : inst2 (one : PTm 2) (var 0) (Syn.shift z) = (one : PTm (n + 1)) := by
      simp [inst2, one]
    have hsh : Syn.shift (one : PTm n) = (one : PTm (n + 1)) := by
      simp [Syn.shift, one]
    rw [heq, hsh]
    exact le_refl one
  exact le_congr (.eqRefl _) (congrAp2 powF (one_mul _) (.eqRefl Y))
    (weighted_short_higher_cost_le_cap (one : PTm 2) X Y z one hx hxy hw)

/-- Short-window full-to-prime reduction for any weight cap `W` on `i < Y`. -/
theorem weighted_short_class_le_prime_mul_cost (w : PTm 2) (X Y z W : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 w (var 0) (Syn.shift z)) (Syn.shift W))) :
    Γ ⊢[PRAAx] le (projectedProduct w windowProfile X Y z)
                  (projectedProduct w primeOnlyProfile X Y z *
                    pw Y (W * (isqrt Y * monus Y X))) :=
  le_congr (weighted_window_split w X Y z).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (weighted_short_higher_cost_le_cap w X Y z W hx hxy hw))

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
