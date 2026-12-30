import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogAndRoundedRateCertificates
import IPRADerivations.Analysis.Polynomials.Valuations.ClippedFamily
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Norm
import IPRADerivations.Foundations.ClippedValuationAndAverageBudgets

/-! # Clipped-valuation and cyclotomic-average norm certificates

Zero-`GRH` module extending `DyadicLogAndRoundedRateCertificates` with:
1. Clipped-valuation two-sided bounds, change, and recovery
   (`valClip_bounds_and_change`, `valClip_low_and_recover`) via `ClippedValue`
   and `ClippedFamily`.
2. Family row recovery (`clipped_family_row_and_recover`) via `ClippedFamily`.
3. Cyclotomic-average grid evaluation, step decrease, total bound, and
   common-column selection (`cyclotomic_grid_and_step`,
   `cyclotomic_total_and_common_column`) via `CyclotomicAverage`.
4. Unclipping, specialization, old-point transfer, and norm nonvanishing
   (`cyclotomic_unclip_and_norm_sum`, `cyclotomic_norm_at_and_nonzero`,
   `cyclotomic_specialize_with_norms`, `cyclotomic_move_points_with_norms`,
   `cyclotomic_level_and_ready`, `cyclotomic_root_period_and_radius`).
5. Six `CorrectedGramData` integration theorems proving nonvanishing of both
   cyclotomic-average norm scalars `CyclotomicAverage.norm p_G ...` and `CyclotomicAverage.norm p_Z ...` directly
   from `CyclotomicAverage.norm_at`:
   - `direct_cyclotomicNorm_log`
   - `direct_cyclotomicNorm_log_of_logSign`
   - `direct_cyclotomicNorm_log_of_targets`
   - `direct_cyclotomicNorm_log_of_old`
   - `cyclotomicNormScaledSplit_log`
   - `cyclotomicNormBinaryAddressed_log`

Structured into two namespaces matching Waves 25–60:
1. `LeanProofs.IPRA.Analysis.ClippedValuationAndAverageCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ClippedValuationAndAverageCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.ClippedFamily (recover row_le)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
  (aggregate_charge common_column commuting cost decrease degree
   divided each evaluation_right index level level_spec minimum move_points
   newSum normCost normSum normSum_eq norm_at norm_of_finite old pivot raw
   ready ready_of_targets root root_period radius_le select specialize targets
   total total_step unclip valid value)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix (consecutive)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss (denom limit)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (difference)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclotomicLattice (action)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixHorner (central)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.ClippedValuationAndAverageBudgets
  (lt_charge_guard_of_le one_le_of_two_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Two-sided clipped-valuation enclosure and change bound. -/
theorem valClip_bounds_and_change (G c u v : PTm n) :
    Γ ⊢[PRAAx]
      valLE G (valClip G c v) ⋏
      valLE (valClip G c v) (valAdd G c) ⋏
      valLE (valClip G c u) (valAdd (valClip G c v) c) :=
  .andI (valClip_lower G c v) (.andI (valClip_upper G c v) (valClip_change G c u v))

/-- 2. Low-value clipping paired with strict-threshold unclipping recovery. -/
theorem valClip_low_and_recover (G c v w : PTm n)
    (hlo : Γ ⊢[PRAAx] valLE v G)
    (hw : Γ ⊢[PRAAx] valLE (valClip G c v) w)
    (hsmall : Γ ⊢[PRAAx] valLT w (valAdd G c)) :
    Γ ⊢[PRAAx] valLE (valClip G c v) G ⋏ valLE v w :=
  .andI (valClip_low c hlo) (valLE_of_valClip hw hsmall)

/-- 3. Clipped-family row bound paired with finite-cap recovery. -/
theorem clipped_family_row_and_recover (A T : PTm 2) (K x z c b w C s j : PTm n)
    (hf : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      valLE (inst2 T (var 0) (Syn.shift z)) (inst2 A (var 0) (Syn.shift x))))
    (hsum : Γ ⊢[PRAAx] valLE (valSum A K x) (valAdd (valSum T K z) c))
    (hj : Γ ⊢[PRAAx] lt j K)
    (hC : Γ ⊢[PRAAx] le two C) (hfb : Γ ⊢[PRAAx] valIsFin b)
    (hwb : Γ ⊢[PRAAx] valLE w (valAdd b (valFin one C)))
    (heq : Γ ⊢[PRAAx] w ≐ valClip b (valFin one one) s) :
    Γ ⊢[PRAAx]
      valLE (inst2 A j x) (valAdd (inst2 T j z) c) ⋏
      valLE s w :=
  .andI (row_le hf ha hsum hj) (recover hC hfb hwb heq)

/-- 4. Cyclotomic-average grid evaluation paired with score-step decrease. -/
theorem cyclotomic_grid_and_step (p U m H h N X r i k : PTm n)
    (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (high : Γ ⊢[PRAAx] valLT (minimum p U m H h N X r)
      (_root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage.score p U m H h N X r i)) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx]
      consecutive p U m H h i k (value p U m H h N X i) (value p U m H h N X (i + k))
        (value p U m H h N Y (i + k)) ⋏
      valLE (minimum p U m H h N Y (succ r)) (minimum p U m H h N X r) ⋏
      lt (index p U m H h N Y (succ r)) (index p U m H h N X r) :=
  .andI (evaluation_right i k s) (decrease s high)

/-- 5. Aggregate charge bound and common-column selection with relaxed cap/degree guards. -/
theorem cyclotomic_charge_and_common_column (X T : PTm 2)
    (p U m H h N z K C C_hi J_hi : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (hCle : Γ ⊢[PRAAx] le C C_hi)
    (hJle : Γ ⊢[PRAAx] le (degree X p U m H h N z K) J_hi)
    (small : Γ ⊢[PRAAx] lt (p * C_hi * (h + two) * J_hi) (denom p h)) :
    let i := select X T p U m H h N z K
    Γ ⊢[PRAAx]
      valLE (valNatMul (degree X p U m H h N z K)
        (_root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage.charge p h))
        (valNatMul (pw p h) (valFin one C)) ⋏
      valLE (cost X T p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) := by
  have hs := lt_charge_guard_of_le p C C_hi h (degree X p U m H h N z K) J_hi (denom p h)
    hCle hJle small
  exact .andI (aggregate_charge hp hC hs) (common_column hp hC s hs)

/-- 6. Unclipping paired with exact `normSum` equality and total upper bound. -/
theorem cyclotomic_unclip_and_norm_sum (X T : PTm 2)
    (p U m H h N z K i C : PTm n)
    (hC : Γ ⊢[PRAAx] le two C)
    (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (c : Γ ⊢[PRAAx] commuting X U m N z K)
    (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T p U m H h N z K i) (valAdd (valSum T K z) (valFin one C))) :
    Γ ⊢[PRAAx]
      each X T p U m H h N z K i C ⋏
      valEq (newSum X p U m H h N z K i) (normSum X p U m H h N z K i) ⋏
      valLE (newSum X p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) := by
  have hu := unclip hC fin a
  exact .andI hu.andE₁ (.andI (normSum_eq s dim c fin hu.andE₁) hu.andE₂)

/-- 7. Single-index norm nonvanishing, valuation identity, and upper bound at `j < K`. -/
theorem cyclotomic_norm_at_and_nonzero (X T : PTm 2)
    (p U m H h N z K i C j : PTm n)
    (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (c : Γ ⊢[PRAAx] commuting X U m N z K)
    (f : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] each X T p U m H h N z K i C) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx]
      nonzero (CyclotomicAverage.norm p U m H h N (inst2 X j z) i) ⋏
      valEq (raw p U m H h N (inst2 X j z) i) (normCost p U m H h N (inst2 X j z) i) ⋏
      valLE (normCost p U m H h N (inst2 X j z) i) (valAdd (inst2 T j z) (valFin one C)) :=
  norm_at s dim c f a hj

/-- 8. Direct `norm_of_finite` valuation identity for a single polynomial `x`. -/
theorem cyclotomic_single_norm_and_cost (p U m H h N x i : PTm n)
    (s : Γ ⊢[PRAAx] valid p U m H h N x)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (c : Γ ⊢[PRAAx] central m N x (difference U m))
    (f : Γ ⊢[PRAAx] valIsFin (raw p U m H h N x i)) :
    Γ ⊢[PRAAx]
      nonzero (CyclotomicAverage.norm p U m H h N x i) ⋏
      valEq (raw p U m H h N x i) (normCost p U m H h N x i) :=
  norm_of_finite s dim c f

/-- 9. `level_spec` paired with `ready_of_targets` at the automatically chosen level. -/
theorem cyclotomic_level_and_ready (X T : PTm 2)
    (p U m H N z K C L B r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p * C) B) H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one)) :
    let h := level X p U m H N z K C L B
    Γ ⊢[PRAAx]
      le L h ⋏ lt h (limit L (p * C) B) ⋏
      lt (p * C * (h + two) * degree X p U m H h N z K) (denom p h) ⋏
      ready X T p U m H h N z K := by
  have ls := level_spec hp hN hC hr hL t cap
  have rd := ready_of_targets hp s hN hr hL ls.andE₁
    (le_of_lt (lt_of_lt_of_le ls.andE₂.andE₁ large)) t
  exact .andI ls.andE₁ (.andI ls.andE₂.andE₁ (.andI ls.andE₂.andE₂ rd))

/-- 10. Full `specialize` package yielding `nonzero (norm ...)` and `normSum_eq` at `j < K`. -/
theorem cyclotomic_specialize_with_norms (X T : PTm 2)
    (p U m H N z K C L B r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p * C) B) H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one))
    (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (c : Γ ⊢[PRAAx] commuting X U m N z K)
    (hj : Γ ⊢[PRAAx] lt j K) :
    let h := level X p U m H N z K C L B
    let i := select X T p U m H h N z K
    Γ ⊢[PRAAx]
      nonzero (CyclotomicAverage.norm p U m H h N (inst2 X j z) i) ⋏
      valLE (normCost p U m H h N (inst2 X j z) i) (valAdd (inst2 T j z) (valFin one C)) ⋏
      valEq (newSum X p U m H h N z K i) (normSum X p U m H h N z K i) := by
  have sp := specialize hp s hN hC hr hL large t cap
  have ls := level_spec hp hN (one_le_of_two_le C hC) hr hL t cap
  have rd := ready_of_targets hp s hN hr hL ls.andE₁
    (le_of_lt (lt_of_lt_of_le ls.andE₂.andE₁ large)) t
  have fin := valIsFin_of_valLE_fin cap (valFin_isFin B one)
  have he := sp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have na := norm_at rd dim c fin he hj
  exact .andI na.andE₁ (.andI na.andE₂.andE₂ (normSum_eq rd dim c fin he))

/-- 11. Full `move_points` package yielding `nonzero (norm ...)` and `normSum_eq` from old points. -/
theorem cyclotomic_move_points_with_norms (X A T : PTm 2)
    (p U m H N z K C L B r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p * C) B) H)
    (t : Γ ⊢[PRAAx] old X A T p U m H N z K r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one))
    (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (c : Γ ⊢[PRAAx] commuting X U m N z K)
    (hj : Γ ⊢[PRAAx] lt j K) :
    let h := level X p U m H N z K C L B
    let i := select X T p U m H h N z K
    Γ ⊢[PRAAx]
      nonzero (CyclotomicAverage.norm p U m H h N (inst2 X j z) i) ⋏
      valLE (normCost p U m H h N (inst2 X j z) i) (valAdd (inst2 T j z) (valFin one C)) ⋏
      valEq (newSum X p U m H h N z K i) (normSum X p U m H h N z K i) :=
  cyclotomic_specialize_with_norms X T p U m H N z K C L B r j
    hp s hN hC hr hL large
    (_root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage.targets_of_old
      hp s hN hL t)
    cap dim c hj

#print axioms valClip_bounds_and_change
#print axioms valClip_low_and_recover
#print axioms clipped_family_row_and_recover
#print axioms cyclotomic_grid_and_step
#print axioms cyclotomic_charge_and_common_column
#print axioms cyclotomic_unclip_and_norm_sum
#print axioms cyclotomic_norm_at_and_nonzero
#print axioms cyclotomic_single_norm_and_cost
#print axioms cyclotomic_level_and_ready
#print axioms cyclotomic_specialize_with_norms
#print axioms cyclotomic_move_points_with_norms

end LeanProofs.IPRA.Analysis.ClippedValuationAndAverageCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.ClippedValuationAndAverageCertificates
  (cyclotomic_move_points_with_norms cyclotomic_specialize_with_norms)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
  (commuting each level norm_at old ready select targets)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss (denom limit)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclotomicLattice (action)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound under)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. Direct `logBound` with both scalar nonvanishing proofs discharged by `CyclotomicAverage.norm_at`. -/
theorem direct_cyclotomicNorm_log (a : CorrectedGramData n)
    (X_G T_G : PTm 2) (p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G j_G : PTm n)
    (X_Z T_Z : PTm 2) (p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z j_Z : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (sG : Δ ⊢[PRAAx] ready X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G)
    (dimG : Δ ⊢[PRAAx] m_G ≐ denom p_G H_G) (cG : Δ ⊢[PRAAx] commuting X_G U_G m_G N_G z_G K_G)
    (fG : Δ ⊢[PRAAx] valIsFin (valSum T_G K_G z_G))
    (eG : Δ ⊢[PRAAx] each X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G)
    (hjG : Δ ⊢[PRAAx] lt j_G K_G)
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed (CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (sZ : Δ ⊢[PRAAx] ready X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z)
    (dimZ : Δ ⊢[PRAAx] m_Z ≐ denom p_Z H_Z) (cZ : Δ ⊢[PRAAx] commuting X_Z U_Z m_Z N_Z z_Z K_Z)
    (fZ : Δ ⊢[PRAAx] valIsFin (valSum T_Z K_Z z_Z))
    (eZ : Δ ⊢[PRAAx] each X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z)
    (hjZ : Δ ⊢[PRAAx] lt j_Z K_Z)
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed (CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    let q_G := CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G
    let q_Z := CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.constScalars_log_of_strict _ _ r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (norm_at sG dimG cG fG eG hjG).andE₁
    (norm_at sZ dimZ cZ fZ eZ hjZ).andE₁
    hD_rk hqG_cap hqZ_cap

/-- 13. Direct `logBound` combining `CyclotomicAverage.norm_at` nonvanishing with pure `under` log-sign bounds. -/
theorem direct_cyclotomicNorm_log_of_logSign (a : CorrectedGramData n)
    (X_G T_G : PTm 2) (p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G j_G : PTm n)
    (X_Z T_Z : PTm 2) (p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z j_Z : PTm n)
    (r P D T_lG T_lZ : PTm n) (a_G b_G a_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (sG : Δ ⊢[PRAAx] ready X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G)
    (dimG : Δ ⊢[PRAAx] m_G ≐ denom p_G H_G) (cG : Δ ⊢[PRAAx] commuting X_G U_G m_G N_G z_G K_G)
    (fG : Δ ⊢[PRAAx] valIsFin (valSum T_G K_G z_G))
    (eG : Δ ⊢[PRAAx] each X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G)
    (hjG : Δ ⊢[PRAAx] lt j_G K_G)
    (hTG : Δ ⊢[PRAAx] le one T_lG)
    (hqG : Δ ⊢[PRAAx] under (zabs (numeratorOf (CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G)))
      (denominatorOf (CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G)) T_lG a_G)
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum T_lG b_G)
    (hsumG : Δ ⊢[PRAAx] zle (a_G + b_G) (ZT.ofNat zero))
    (sZ : Δ ⊢[PRAAx] ready X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z)
    (dimZ : Δ ⊢[PRAAx] m_Z ≐ denom p_Z H_Z) (cZ : Δ ⊢[PRAAx] commuting X_Z U_Z m_Z N_Z z_Z K_Z)
    (fZ : Δ ⊢[PRAAx] valIsFin (valSum T_Z K_Z z_Z))
    (eZ : Δ ⊢[PRAAx] each X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z)
    (hjZ : Δ ⊢[PRAAx] lt j_Z K_Z)
    (hTZ : Δ ⊢[PRAAx] le one T_lZ)
    (hqZ : Δ ⊢[PRAAx] under (zabs (numeratorOf (CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z)))
      (denominatorOf (CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z)) T_lZ a_Z)
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum T_lZ b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (a_Z + b_Z) (ZT.ofNat zero)) :
    let q_G := CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G
    let q_Z := CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.direct_logSign_log _ _ r P D T_lG T_lZ a_G b_G a_Z b_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (norm_at sG dimG cG fG eG hjG).andE₁
    (norm_at sZ dimZ cZ fZ eZ hjZ).andE₁
    hD_rk hTG hqG hinvG hsumG hTZ hqZ hinvZ hsumZ

/-- 14. Direct `logBound` from cyclotomic `targets` at the automatically selected levels and columns. -/
theorem direct_cyclotomicNorm_log_of_targets (a : CorrectedGramData n)
    (X_G T_G : PTm 2) (p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G r_G j_G : PTm n)
    (X_Z T_Z : PTm 2) (p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z r_Z j_Z : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hpG : Δ ⊢[PRAAx] prime p_G) (saG : Δ ⊢[PRAAx] action p_G U_G m_G H_G)
    (hNG : Δ ⊢[PRAAx] le one N_G) (hCG : Δ ⊢[PRAAx] le two C_G)
    (hrG : Δ ⊢[PRAAx] le one r_G) (hLG : Δ ⊢[PRAAx] le one L_G)
    (largeG : Δ ⊢[PRAAx] le (limit L_G (p_G * C_G) B_G) H_G)
    (tG : Δ ⊢[PRAAx] targets X_G T_G p_G U_G m_G H_G N_G z_G K_G r_G L_G)
    (capG : Δ ⊢[PRAAx] valLE (valSum T_G K_G z_G) (valFin B_G one))
    (dimG : Δ ⊢[PRAAx] m_G ≐ denom p_G H_G) (cG : Δ ⊢[PRAAx] commuting X_G U_G m_G N_G z_G K_G)
    (hjG : Δ ⊢[PRAAx] lt j_G K_G)
    (hqG_cap : Δ ⊢[PRAAx] bounded
      (embed (CyclotomicAverage.norm p_G U_G m_G H_G (level X_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G) N_G
        (inst2 X_G j_G z_G) (select X_G T_G p_G U_G m_G H_G
          (level X_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G) N_G z_G K_G)))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime p_Z) (saZ : Δ ⊢[PRAAx] action p_Z U_Z m_Z H_Z)
    (hNZ : Δ ⊢[PRAAx] le one N_Z) (hCZ : Δ ⊢[PRAAx] le two C_Z)
    (hrZ : Δ ⊢[PRAAx] le one r_Z) (hLZ : Δ ⊢[PRAAx] le one L_Z)
    (largeZ : Δ ⊢[PRAAx] le (limit L_Z (p_Z * C_Z) B_Z) H_Z)
    (tZ : Δ ⊢[PRAAx] targets X_Z T_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z r_Z L_Z)
    (capZ : Δ ⊢[PRAAx] valLE (valSum T_Z K_Z z_Z) (valFin B_Z one))
    (dimZ : Δ ⊢[PRAAx] m_Z ≐ denom p_Z H_Z) (cZ : Δ ⊢[PRAAx] commuting X_Z U_Z m_Z N_Z z_Z K_Z)
    (hjZ : Δ ⊢[PRAAx] lt j_Z K_Z)
    (hqZ_cap : Δ ⊢[PRAAx] bounded
      (embed (CyclotomicAverage.norm p_Z U_Z m_Z H_Z (level X_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z) N_Z
        (inst2 X_Z j_Z z_Z) (select X_Z T_Z p_Z U_Z m_Z H_Z
          (level X_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z) N_Z z_Z K_Z)))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    let h_G := level X_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G
    let i_G := select X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G
    let h_Z := level X_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z
    let i_Z := select X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z
    let q_G := CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G
    let q_Z := CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.constScalars_log_of_strict _ _ r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (cyclotomic_specialize_with_norms X_G T_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G r_G j_G
      hpG saG hNG hCG hrG hLG largeG tG capG dimG cG hjG).andE₁
    (cyclotomic_specialize_with_norms X_Z T_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z r_Z j_Z
      hpZ saZ hNZ hCZ hrZ hLZ largeZ tZ capZ dimZ cZ hjZ).andE₁
    hD_rk hqG_cap hqZ_cap

/-- 15. Direct `logBound` from cyclotomic `old` point hypotheses at automatically selected levels and columns. -/
theorem direct_cyclotomicNorm_log_of_old (a : CorrectedGramData n)
    (X_G A_G T_G : PTm 2) (p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G r_G j_G : PTm n)
    (X_Z A_Z T_Z : PTm 2) (p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z r_Z j_Z : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hpG : Δ ⊢[PRAAx] prime p_G) (saG : Δ ⊢[PRAAx] action p_G U_G m_G H_G)
    (hNG : Δ ⊢[PRAAx] le one N_G) (hCG : Δ ⊢[PRAAx] le two C_G)
    (hrG : Δ ⊢[PRAAx] le one r_G) (hLG : Δ ⊢[PRAAx] le one L_G)
    (largeG : Δ ⊢[PRAAx] le (limit L_G (p_G * C_G) B_G) H_G)
    (tG : Δ ⊢[PRAAx] old X_G A_G T_G p_G U_G m_G H_G N_G z_G K_G r_G L_G)
    (capG : Δ ⊢[PRAAx] valLE (valSum T_G K_G z_G) (valFin B_G one))
    (dimG : Δ ⊢[PRAAx] m_G ≐ denom p_G H_G) (cG : Δ ⊢[PRAAx] commuting X_G U_G m_G N_G z_G K_G)
    (hjG : Δ ⊢[PRAAx] lt j_G K_G)
    (hqG_cap : Δ ⊢[PRAAx] bounded
      (embed (CyclotomicAverage.norm p_G U_G m_G H_G (level X_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G) N_G
        (inst2 X_G j_G z_G) (select X_G T_G p_G U_G m_G H_G
          (level X_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G) N_G z_G K_G)))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime p_Z) (saZ : Δ ⊢[PRAAx] action p_Z U_Z m_Z H_Z)
    (hNZ : Δ ⊢[PRAAx] le one N_Z) (hCZ : Δ ⊢[PRAAx] le two C_Z)
    (hrZ : Δ ⊢[PRAAx] le one r_Z) (hLZ : Δ ⊢[PRAAx] le one L_Z)
    (largeZ : Δ ⊢[PRAAx] le (limit L_Z (p_Z * C_Z) B_Z) H_Z)
    (tZ : Δ ⊢[PRAAx] old X_Z A_Z T_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z r_Z L_Z)
    (capZ : Δ ⊢[PRAAx] valLE (valSum T_Z K_Z z_Z) (valFin B_Z one))
    (dimZ : Δ ⊢[PRAAx] m_Z ≐ denom p_Z H_Z) (cZ : Δ ⊢[PRAAx] commuting X_Z U_Z m_Z N_Z z_Z K_Z)
    (hjZ : Δ ⊢[PRAAx] lt j_Z K_Z)
    (hqZ_cap : Δ ⊢[PRAAx] bounded
      (embed (CyclotomicAverage.norm p_Z U_Z m_Z H_Z (level X_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z) N_Z
        (inst2 X_Z j_Z z_Z) (select X_Z T_Z p_Z U_Z m_Z H_Z
          (level X_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z) N_Z z_Z K_Z)))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    let h_G := level X_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G
    let i_G := select X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G
    let h_Z := level X_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z
    let i_Z := select X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z
    let q_G := CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G
    let q_Z := CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.constScalars_log_of_strict _ _ r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (cyclotomic_move_points_with_norms X_G A_G T_G p_G U_G m_G H_G N_G z_G K_G C_G L_G B_G r_G j_G
      hpG saG hNG hCG hrG hLG largeG tG capG dimG cG hjG).andE₁
    (cyclotomic_move_points_with_norms X_Z A_Z T_Z p_Z U_Z m_Z H_Z N_Z z_Z K_Z C_Z L_Z B_Z r_Z j_Z
      hpZ saZ hNZ hCZ hrZ hLZ largeZ tZ capZ dimZ cZ hjZ).andE₁
    hD_rk hqG_cap hqZ_cap

/-- 16. Direct `logBound` for scaled split-buffer tables with cyclotomic-average norm nonvanishing. -/
theorem cyclotomicNormScaledSplit_log (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G_aux : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (X_G T_G : PTm 2) (p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G j_G : PTm n)
    (X_Z T_Z : PTm 2) (p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z j_Z : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).D)
    (sG : Δ ⊢[PRAAx] ready X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G)
    (dimG : Δ ⊢[PRAAx] m_G ≐ denom p_G H_G) (cG : Δ ⊢[PRAAx] commuting X_G U_G m_G N_G z_G K_G)
    (fG : Δ ⊢[PRAAx] valIsFin (valSum T_G K_G z_G))
    (eG : Δ ⊢[PRAAx] each X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G)
    (hjG : Δ ⊢[PRAAx] lt j_G K_G)
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed (CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
    (sZ : Δ ⊢[PRAAx] ready X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z)
    (dimZ : Δ ⊢[PRAAx] m_Z ≐ denom p_Z H_Z) (cZ : Δ ⊢[PRAAx] commuting X_Z U_Z m_Z N_Z z_Z K_Z)
    (fZ : Δ ⊢[PRAAx] valIsFin (valSum T_Z K_Z z_Z))
    (eZ : Δ ⊢[PRAAx] each X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z)
    (hjZ : Δ ⊢[PRAAx] lt j_Z K_Z)
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed (CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    let q_G := CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G
    let q_Z := CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z
    Δ ⊢[PRAAx] logBound ((fm.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_cyclotomicNorm_log
    X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G j_G
    X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z j_Z
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk
    sG dimG cG fG eG hjG hqG_cap sZ dimZ cZ fZ eZ hjZ hqZ_cap

/-- 17. Direct `logBound` for binary-addressed tables with cyclotomic-average norm nonvanishing. -/
theorem cyclotomicNormBinaryAddressed_log (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G_aux : PTm n)
    (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (X_G T_G : PTm 2) (p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G j_G : PTm n)
    (X_Z T_Z : PTm 2) (p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z j_Z : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).D)
    (sG : Δ ⊢[PRAAx] ready X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G)
    (dimG : Δ ⊢[PRAAx] m_G ≐ denom p_G H_G) (cG : Δ ⊢[PRAAx] commuting X_G U_G m_G N_G z_G K_G)
    (fG : Δ ⊢[PRAAx] valIsFin (valSum T_G K_G z_G))
    (eG : Δ ⊢[PRAAx] each X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G)
    (hjG : Δ ⊢[PRAAx] lt j_G K_G)
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed (CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G))
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
    (sZ : Δ ⊢[PRAAx] ready X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z)
    (dimZ : Δ ⊢[PRAAx] m_Z ≐ denom p_Z H_Z) (cZ : Δ ⊢[PRAAx] commuting X_Z U_Z m_Z N_Z z_Z K_Z)
    (fZ : Δ ⊢[PRAAx] valIsFin (valSum T_Z K_Z z_Z))
    (eZ : Δ ⊢[PRAAx] each X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z)
    (hjZ : Δ ⊢[PRAAx] lt j_Z K_Z)
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed (CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z))
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    let q_G := CyclotomicAverage.norm p_G U_G m_G H_G h_G N_G (inst2 X_G j_G z_G) i_G
    let q_Z := CyclotomicAverage.norm p_Z U_Z m_Z H_Z h_Z N_Z (inst2 X_Z j_Z z_Z) i_Z
    Δ ⊢[PRAAx] logBound ((fm.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.cyclotomicNormScaledSplit_log B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    X_G T_G p_G U_G m_G H_G h_G N_G z_G K_G i_G C_G j_G
    X_Z T_Z p_Z U_Z m_Z H_Z h_Z N_Z z_Z K_Z i_Z C_Z j_Z
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk
    sG dimG cG fG eG hjG hqG_cap sZ dimZ cZ fZ eZ hjZ hqZ_cap

#print axioms direct_cyclotomicNorm_log
#print axioms direct_cyclotomicNorm_log_of_logSign
#print axioms direct_cyclotomicNorm_log_of_targets
#print axioms direct_cyclotomicNorm_log_of_old
#print axioms cyclotomicNormScaledSplit_log
#print axioms cyclotomicNormBinaryAddressed_log

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
