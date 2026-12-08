import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailSumDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailSumTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrimePowerCoefficients

/-!
# The sum of the real weights at `3/4` over the proper prime powers

A prime power `t = p^j` with `j ≥ 2` is `m²` or `m²·p` with `m = p^⌊j/2⌋`, and in the second case
`p` is the least prime factor of `m`. So the proper prime powers are among the values of the two maps

    m ↦ m²,    m ↦ m²·q(m),    q(m) = min(base m, m),

where `base m` is the least prime factor of `m ≥ 2` (`RetainedPrimePowerCoefficients.base`). At a
value `t` of either map, `m² ≤ t ≤ m³`, hence `t^(-3/4) ≤ m^(-3/2)`.

* `powerBody`: the body `t ↦ Σ_{m ≤ N} ([m² = t] + [m²·q(m) = t])·binaryLength t·(w(t) + 1)` with
  `w(t) = rootWeight K a b t`, given as a sum of two bodies
  `PrimeWindowTowerTailSumTransfer.imageBody`.
* `power_point`: at a prime power `t ≤ N` with the exponent at least `2` its value is at least
  `binaryLength t·(w(t) + 1)`.
* `power_sum_bound`: for `4·a = 3·b`, `b ≥ 1` and `N·binaryLength N ≤ 2^K`,

      Σ_{t ≤ M} powerBody t ≤ 396·2^K    for every `M`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowPowers

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RawCharacterDyadicRate (gap)
open RetainedPrimePowerCoefficients (base base_at_power base_divides base_prime exponent indicator
  indicator_support subst_base)
open PrimeWindowTowerTailSumDyadic
open PrimeWindowTowerTailSumTransfer

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The two maps -/

/-- The least prime factor of `m`, cut at `m`. -/
def rootFactor (m : PTm n) : PTm n := monus (base m) (monus (base m) m)

ipra_subst rootFactor [subst_base]

/-- The index of `m²` as a function of the index of `m`. -/
def squareIndex : PTm 1 := pred (succ (var 0)*succ (var 0))

/-- The index of `m²·q(m)` as a function of the index of `m`. -/
def cubicIndex : PTm 1 := pred ((succ (var 0)*succ (var 0))*rootFactor (succ (var 0)))

theorem square_index_at (j : PTm n) : Syn.subst ![j] squareIndex = pred (succ j*succ j) := by
  simp only [squareIndex, PTm.subst_pred, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero]

theorem cubic_index_at (j : PTm n) :
    Syn.subst ![j] cubicIndex = pred ((succ j*succ j)*rootFactor (succ j)) := by
  simp only [cubicIndex, PTm.subst_pred, PTm.subst_mul, subst_rootFactor,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero]

theorem root_factor_le (m : PTm n) : Γ ⊢[PRAAx] le (rootFactor m) m :=
  Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_comm _ _) (Common.le_add_monus _ _))

/-- `q(m) = base m` if `base m ≤ m`. -/
theorem root_factor_eq (m : PTm n) (h : Γ ⊢[PRAAx] le (base m) m) :
    Γ ⊢[PRAAx] rootFactor m ≐ base m :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

theorem root_factor_positive (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (rootFactor m) := by
  have hb : Γ ⊢[PRAAx] le one (base m) := le_trans Common.one_le_two (base_prime m).andE₁
  refine .orE (le_total (base m) m) ?_ ?_
  · exact le_congr (.eqRefl _) (root_factor_eq m Prf.hyp0).eqSymm hb.wk
  · have e : (le m (base m)::Γ) ⊢[PRAAx] rootFactor m ≐ m := Common.monus_monus_of_le Prf.hyp0
    exact le_congr (.eqRefl _) e.eqSymm hm.wk

/-! ## One value -/

/-- `binaryLength u ≤ j` for `u ≤ 2^j`. -/
theorem length_below (u j : PTm n) (h : Γ ⊢[PRAAx] le u (pw two j)) :
    Γ ⊢[PRAAx] le (binaryLength u) j :=
  .orE (lt_or_le j (binaryLength u))
    (le_lt_absurd _ h.wk (below_length u j Prf.hyp0)) Prf.hyp0

/-- The weight at a square. -/
theorem square_weight (K a b m : PTm n) :
    Γ ⊢[PRAAx] rootWeight K a b (m*m) ≐ rootWeight K (a+a) b m := by
  have e : Γ ⊢[PRAAx] pw (m*m) a ≐ pw m (a+a) :=
    (pw_mul_bases m m a).eqTrans (pw_add m a a).eqSymm
  rw [rootWeight_eq_sum, rootWeight_eq_sum]
  exact congrAp2 (sumF rwB) (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT e (.eqRefl _)))

/-- The summand at an integer between `m²` and `m³`. -/
theorem value_between (K a b m u : PTm n) (low : Γ ⊢[PRAAx] le (m*m) u)
    (high : Γ ⊢[PRAAx] le u ((m*m)*m)) :
    Γ ⊢[PRAAx] le (binaryLength u*succ (rootWeight K a b u))
      (num 3*(binaryLength m*succ (rootWeight K (a+a) b m))) := by
  let B := binaryLength m
  have hm := (binary_length_correct (Γ := Γ) m).andE₁
  have cube : Γ ⊢[PRAAx] (unit B*unit B)*unit B ≐ pw two (num 3*B) :=
    ((congrMul (pw_add two B B).eqSymm (.eqRefl _)).eqTrans (pw_add two (B+B) B).eqSymm).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have len : Γ ⊢[PRAAx] le (binaryLength u) (num 3*B) :=
    length_below u _ (le_trans high
      (le_congr (.eqRefl _) cube (Common.mul_le_mul (Common.mul_le_mul hm hm) hm)))
  have weight : Γ ⊢[PRAAx] le (rootWeight K a b u) (rootWeight K (a+a) b m) :=
    le_congr (.eqRefl _) (square_weight K a b m) (rw_anti K a b low)
  exact le_congr (.eqRefl _) (mul_assoc _ _ _) (Common.mul_le_mul len (Order.succ_le_succ weight))

/-- The summand at an index `i = u - 1` with `m² ≤ u ≤ m³`. -/
private theorem body_between (K a b m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (low : Γ ⊢[PRAAx] le (m*m) u) (high : Γ ⊢[PRAAx] le u ((m*m)*m)) :
    Γ ⊢[PRAAx] le (inst2 ceilBody (pred u) (massData K a b))
      (num 3*(binaryLength m*succ (rootWeight K (a+a) b m))) := by
  have pos : Γ ⊢[PRAAx] u ≐ succ (pred u) :=
    Common.pos_of_one_le (le_trans (positive_product _ _ hm hm) low)
  have e : Γ ⊢[PRAAx] inst2 ceilBody (pred u) (massData K a b) ≐
      binaryLength u*succ (rootWeight K a b u) := by
    refine (ceil_body_at (pred u) K a b).eqTrans ?_
    ipra_congr (binaryLength (var 0)*succ (rootWeight (var 1) (var 2) (var 3) (var 0)) : PTm 4) with
      [pos.eqSymm, .eqRefl K, .eqRefl a, .eqRefl b]
  exact le_congr e.eqSymm (.eqRefl _) (value_between K a b m u low high)

/-! ## The sum -/

/-- The values at the squares and at the numbers `m²·q(m)`, with the parameter
`pairT N (massData K a b)`. -/
def powerBody : PTm 2 := addBody (imageBody ceilBody squareIndex) (imageBody ceilBody cubicIndex)

private theorem pulled_sum (h : PTm 1) (K a b N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] num 4*a ≐ num 3*b) (hK : Γ ⊢[PRAAx] le (N*binaryLength N) (unit K))
    (value : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (j : PTm m), ∃ u : PTm m,
      Syn.subst ![j] h = pred u ∧ (Δ ⊢[PRAAx] le (succ j*succ j) u) ∧
        (Δ ⊢[PRAAx] le u ((succ j*succ j)*succ j))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (pullBody ceilBody h)) N (massData K a b)) (num 198*unit K) := by
  have gapped : Γ ⊢[PRAAx] gap two (a+a) b := by
    refine .andI ?_ ?_
    · apply Common.mul_cancel_le (c := two) Common.one_le_two
      ipra_le 𝔞 b with natEq ha
    · ipra_le 0 with natEq ha
  have total := ceil_sum_bound two K (a+a) b N hb Common.one_le_two gapped hK
  have rows : Γ ⊢[PRAAx] le (ap2 (sumF (pullBody ceilBody h)) N (massData K a b))
      (ap2 (sumF (addBody ceilBody (addBody ceilBody ceilBody))) N (massData K (a+a) b)) := by
    refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
    let j : PTm (n+1) := var 0
    let sh (z : PTm n) := Syn.shift z
    have h₁ : Syn.shift (massData K a b) = massData (sh K) (sh a) (sh b) := by
      simp only [sh, Syn.shift, subst_massData]
    have h₂ : Syn.shift (massData K (a+a) b) = massData (sh K) (sh a+sh a) (sh b) := by
      simp only [sh, Syn.shift, subst_massData, PTm.subst_add]
    rw [h₁, h₂, inst2_addBody, inst2_addBody, pull_body_at]
    obtain ⟨u, e, low, high⟩ := value (Δ := lt j (sh N)::Γ.map Fm.shift) j
    rw [e]
    have row := body_between (sh K) (sh a) (sh b) (succ j) u (Common.one_le_succ j) low high
    have c := ceil_body_at (Γ := lt j (sh N)::Γ.map Fm.shift) j (sh K) (sh a+sh a) (sh b)
    exact le_congr (.eqRefl _) (by
      refine Prf.eqTrans ?_ (congrAdd c (congrAdd c c)).eqSymm
      ipra_ring) row
  have e₁ := natEq (sum_add (Γ := Γ) ceilBody (addBody ceilBody ceilBody) N (massData K (a+a) b))
  have e₂ := natEq (sum_add (Γ := Γ) ceilBody ceilBody N (massData K (a+a) b))
  ipra_le sl rows+3*sl total with e₁+e₂

/-- **The sum over the proper prime powers.** -/
theorem power_sum_bound (K a b M N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] num 4*a ≐ num 3*b) (hK : Γ ⊢[PRAAx] le (N*binaryLength N) (unit K)) :
    Γ ⊢[PRAAx] le (ap2 (sumF powerBody) M (pairT N (massData K a b))) (num 396*unit K) := by
  have first := le_trans (image_sum_le (Γ := Γ) ceilBody squareIndex M N (massData K a b))
    (pulled_sum squareIndex K a b N hb ha hK (fun j => ⟨succ j*succ j, square_index_at j,
      le_refl _, le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left _ (Common.one_le_succ j))⟩))
  have second := le_trans (image_sum_le (Γ := Γ) ceilBody cubicIndex M N (massData K a b))
    (pulled_sum cubicIndex K a b N hb ha hK (fun j =>
      ⟨(succ j*succ j)*rootFactor (succ j), cubic_index_at j,
        le_congr (Common.mul_one_right _) (.eqRefl _)
          (mul_le_mul_left _ (root_factor_positive _ (Common.one_le_succ j))),
        mul_le_mul_left _ (root_factor_le _)⟩))
  have e := natEq (sum_add (Γ := Γ) (imageBody ceilBody squareIndex)
    (imageBody ceilBody cubicIndex) M (pairT N (massData K a b)))
  unfold powerBody
  ipra_le sl first+sl second with e

/-! ## A proper prime power -/

/-- **A proper prime power is a value of one of the two maps.** For `t = i + 1 ≤ N` that is a prime
power with the exponent at least `2`. -/
theorem power_point (K a b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (active : Γ ⊢[PRAAx] indicator (succ i) ≐ one)
    (proper : Γ ⊢[PRAAx] le two (exponent (succ i))) :
    Γ ⊢[PRAAx] le (inst2 ceilBody i (massData K a b))
      (inst2 powerBody i (pairT N (massData K a b))) := by
  let t := succ i
  let p := base t
  let e := exponent t
  let k := quo e two
  let r := rem e two
  let m := pw p k
  let j := pred m
  have support := indicator_support t active
  have hp : Γ ⊢[PRAAx] prime p := support.andE₁
  have power : Γ ⊢[PRAAx] pw p e ≐ t := support.andE₂.andE₂
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  have dm := div_mod_at (x := e) (Common.pos_of_one_le (Common.one_le_two (Γ := Γ)))
  have split : Γ ⊢[PRAAx] e ≐ two*k+r := dm.andE₁
  have hk : Γ ⊢[PRAAx] le one k := by
    refine .orE (lt_or_le zero k) Prf.hyp0 ?_
    have small : (le k zero::Γ) ⊢[PRAAx] le (succ e) two := by
      ipra_le sl (dm.andE₂.wk (ψ := le k zero))+2*sl (Prf.hyp0 : (le k zero::Γ) ⊢[PRAAx] le k zero)
        with natEq (split.wk (ψ := le k zero))
    exact le_lt_absurd _ proper.wk small
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le hp1 k
  have mj : Γ ⊢[PRAAx] succ j ≐ m := (Common.pos_of_one_le hm).eqSymm
  have hpm : Γ ⊢[PRAAx] le p m := le_congr (pw_one p) (.eqRefl _) (pw_le_pw_exp hp1 hk)
  have square : Γ ⊢[PRAAx] m*m ≐ pw p (two*k) :=
    (pw_add p k k).eqSymm.eqTrans (congrPw (.eqRefl p) (by ipra_ring))
  have whole : Γ ⊢[PRAAx] t ≐ (m*m)*pw p r :=
    power.eqSymm.eqTrans ((congrPw (.eqRefl p) split).eqTrans
      ((pw_add p (two*k) r).eqTrans (congrMul square.eqSymm (.eqRefl _))))
  have hmt : Γ ⊢[PRAAx] le m t := by
    have rest : Γ ⊢[PRAAx] le one (m*pw p r) := positive_product _ _ hm (pw_one_le hp1 r)
    exact le_congr (Common.mul_one_right m) (by
      exact (mul_assoc m m (pw p r)).eqSymm.eqTrans whole.eqSymm) (mul_le_mul_left m rest)
  have hj : Γ ⊢[PRAAx] lt j N := le_congr mj.eqSymm (.eqRefl _) (le_trans hmt hi)
  have predT : Γ ⊢[PRAAx] pred t ≐ i := pred_succ i
  unfold powerBody
  rw [inst2_addBody]
  refine .orE (lt_or_le zero r) ?_ ?_
  · let Δ := lt zero r::Γ
    have r1 : Δ ⊢[PRAAx] r ≐ one :=
      le_antisymm (Order.le_of_lt_succ dm.andE₂.wk) Prf.hyp0
    have factor : Δ ⊢[PRAAx] rootFactor (succ j) ≐ p := by
      have bm : Δ ⊢[PRAAx] base (succ j) ≐ p := by
        refine Prf.eqTrans ?_ (base_at_power p k hp hk).wk
        ipra_congr (base (var 0) : PTm 1) with [mj.wk] using [subst_base]
      exact (root_factor_eq (succ j)
        (le_congr bm.eqSymm mj.wk.eqSymm hpm.wk)).eqTrans bm
    have value : Δ ⊢[PRAAx] Syn.subst ![j] cubicIndex ≐ i := by
      rw [cubic_index_at]
      refine (congrPred ?_).eqTrans predT.wk
      refine (congrMul (congrMul mj.wk mj.wk) factor).eqTrans ?_
      exact (congrMul (.eqRefl _) ((congrPw (.eqRefl p) r1).eqTrans (pw_one p)).eqSymm).eqTrans
        whole.wk.eqSymm
    exact le_trans (image_point ceilBody cubicIndex i j N (massData K a b) hj.wk value)
      (le_add_left _ _)
  · let Δ := le r zero::Γ
    have r0 : Δ ⊢[PRAAx] r ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have value : Δ ⊢[PRAAx] Syn.subst ![j] squareIndex ≐ i := by
      rw [square_index_at]
      refine (congrPred ?_).eqTrans predT.wk
      refine (congrMul mj.wk mj.wk).eqTrans ?_
      exact ((congrMul (.eqRefl _) ((congrPw (.eqRefl p) r0).eqTrans (pw_zero p))).eqTrans
        (Common.mul_one_right _)).eqSymm.eqTrans whole.wk.eqSymm
    exact le_trans (image_point ceilBody squareIndex i j N (massData K a b) hj.wk value)
      (le_add_right _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowPowers
