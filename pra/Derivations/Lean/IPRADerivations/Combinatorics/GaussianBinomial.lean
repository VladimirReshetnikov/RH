import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Combinatorics.Binomial
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.EvalTactics

/-! # Gaussian `Q`-binomial coefficients and `Q`-factorial divisibility in iPRA

For any radix `Q`, defines the `Q`-factorial
`qFactorial Q m = ∏_{i < m} (Q^{i + 1} − 1)` (definitionally equal to
`ColumnFrames.reduced Q m`) and the Gaussian `Q`-binomial coefficient
`qBinom Q m k = [k ≤ m] · (qFactorial Q m / (qFactorial Q k · qFactorial Q (m − k)))`.

Following the single-induction remainder-sum method of `Combinatorics/Binomial.lean`
(`single_place_packets.md`, §"Norm of a primary function" & item 2), proves in
`Γ ⊢[PRAAx]`:

- `qFactorial_zero`, `qFactorial_succ`, `qFactorial_last`, `qFactorial_pos`;
- `qBinom_gt_zero`: `lt m k → qBinom Q m k ≐ zero`;
- `qBinom_zero_right` and `qBinom_self`:
  `le two Q → qBinom Q m zero ≐ one` and `qBinom Q m m ≐ one`;
- `qBinom_spec` and `qBinom_add_mul`:
  for `Q ≥ 1` and `k ≤ m`,
  `qFactorial Q m ≐ qFactorial Q k * qFactorial Q (monus m k) * qBinom Q m k`,
  and `qFactorial Q (d + e) ≐ qFactorial Q d * qFactorial Q e * qBinom Q (d + e) d`;
- `qBinom_recurrence`:
  for `Q ≥ 2`,
  `qBinom Q (succ m) (succ j) ≐ qBinom Q m (succ j) + pw Q (monus m j) * qBinom Q m j`;
- `qBinom_pos`: `le two Q → le k m → le one (qBinom Q m k)`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.GaussianBinomial

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (rem_zero_of_eq eq_of_rem_zero quo_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## `Q`-factorials `∏_{i < m} (Q^{i + 1} − 1)` -/

/-- Factor body `(Q, i) ↦ Q^{i + 1} − 1`, matching `ColumnFrames.factors`. -/
def qFactorialFactors : PTm 2 := monus (pw (var 1) (succ (var 0))) one

/-- The `Q`-factorial `∏_{i < m} (Q^{i + 1} − 1)` (definitionally `ColumnFrames.reduced Q m`). -/
def qFactorial (Q m : PTm n) : PTm n := ap2 (prodF qFactorialFactors) m Q

ipra_subst qFactorial [subst_ap2]

theorem qFactorial_zero (Q : PTm n) : Γ ⊢[PRAAx] qFactorial Q zero ≐ one :=
  prod_zero _ _

theorem qFactorial_succ (Q m : PTm n) :
    Γ ⊢[PRAAx] qFactorial Q (succ m) ≐ qFactorial Q m * monus (pw Q (succ m)) one := by
  simpa [qFactorial, qFactorialFactors] using prod_succ (Γ := Γ) qFactorialFactors m Q

theorem qFactorial_last {Q m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] qFactorial Q m ≐ qFactorial Q (pred m) * monus (pw Q m) one := by
  have e := Common.pos_of_one_le hm
  exact (congrAp2 (prodF qFactorialFactors) e (.eqRefl Q)).eqTrans
    ((qFactorial_succ Q (pred m)).eqTrans
      (congrMul (.eqRefl _) (congrMonus (congrAp2 powF e.eqSymm (.eqRefl Q)) (.eqRefl one))))

theorem qFactorial_congr {Q Q' m m' : PTm n}
    (hQ : Γ ⊢[PRAAx] Q ≐ Q') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] qFactorial Q m ≐ qFactorial Q' m' :=
  congrAp2 (prodF qFactorialFactors) hm hQ

theorem qFactorial_pos {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m : PTm n) :
    Γ ⊢[PRAAx] le one (qFactorial Q m) := by
  refine Common.one_le_of_pos (prod_pos_bounded qFactorialFactors Q m ?_)
  ipra_enter [_hi] with [hQ]
  let Q' : PTm (n + 1) := Syn.subst (fun i => var i.succ) Q
  let m' : PTm (n + 1) := Syn.subst (fun i => var i.succ) m
  have hsub : inst2 qFactorialFactors (var 0) Q' = monus (pw Q' (succ (var 0))) one := by
    simp [qFactorialFactors, inst2, PTm.subst_monus, pw, subst_ap2, one,
      ConciseIPRA.PTm.subst_succ, PTm.subst_zero]
  rw [hsub]
  apply Common.pos_of_one_le
  have hgt1 : (lt (var 0) m' :: Γ.map Fm.shift) ⊢[PRAAx] lt one (pw Q' (succ (var 0))) :=
    lt_of_lt_of_le hQ (le_base_pw (Common.one_le_succ (var 0)))
  show (lt (var 0) m' :: Γ.map Fm.shift) ⊢[PRAAx] le one (monus (pw Q' (succ (var 0))) one)
  ipra_le sl hgt1 with natEq (eq_add_of_le (le_of_lt hgt1))

theorem qFactorial_base_one {Q m : PTm n}
    (hQ1 : Γ ⊢[PRAAx] Q ≐ one) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] qFactorial Q m ≐ zero := by
  have hp1 : Γ ⊢[PRAAx] pw Q m ≐ one :=
    (congrAp2 powF (.eqRefl m) hQ1).eqTrans (AnalyticNumberTheory.Order.pw_one_base m)
  have hfac0 : Γ ⊢[PRAAx] monus (pw Q m) one ≐ zero :=
    (congrMonus hp1 (.eqRefl one)).eqTrans (monus_self one)
  exact (qFactorial_last hm).eqTrans
    ((congrMul (.eqRefl _) hfac0).eqTrans (IPRA.mul_zero _))

/-! ## Denominator and Gaussian `Q`-binomial definition -/

/-- Denominator `qFactorial Q k * qFactorial Q (m ∸ k)`. -/
def qDen (Q m k : PTm n) : PTm n := qFactorial Q k * qFactorial Q (monus m k)

ipra_subst qDen [PTm.subst_mul, subst_qFactorial, PTm.subst_monus]

/-- Unmasked quotient `qFactorial Q m / qDen Q m k`. -/
private def qBinomRaw (Q m k : PTm n) : PTm n := quo (qFactorial Q m) (qDen Q m k)

/-- Gaussian `Q`-binomial coefficient `[m choose k]_Q`, vanishing for `k > m`. -/
def qBinom (Q m k : PTm n) : PTm n :=
  eqb (monus k m) zero * quo (qFactorial Q m) (qDen Q m k)

ipra_subst qBinom [PTm.subst_mul, subst_eqb, PTm.subst_monus, quo, subst_ap2,
  subst_qFactorial, subst_qDen]

theorem qDen_pos {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m k : PTm n) :
    Γ ⊢[PRAAx] qDen Q m k ≐ succ (pred (qDen Q m k)) :=
  Common.pos_of_one_le (Common.one_le_mul _ _ (qFactorial_pos hQ k) (qFactorial_pos hQ (monus m k)))

theorem qDen_congr {Q m k k' : PTm n} (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] qDen Q m k ≐ qDen Q m k' :=
  congrMul (qFactorial_congr (.eqRefl Q) hk)
    (qFactorial_congr (.eqRefl Q) (congrMonus (.eqRefl m) hk))

theorem qBinom_eq_raw {Q m k : PTm n} (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] qBinom Q m k ≐ quo (qFactorial Q m) (qDen Q m k) :=
  (congrMul (eqb_of_eq hkm) (.eqRefl _)).eqTrans (one_mul _)

theorem qBinom_gt_zero (Q : PTm n) {m k : PTm n} (hgt : Γ ⊢[PRAAx] lt m k) :
    Γ ⊢[PRAAx] qBinom Q m k ≐ zero := by
  have hpos : Γ ⊢[PRAAx] le one (monus k m) := by
    ipra_le sl hgt with natEq (eq_add_of_le (le_of_lt hgt))
  have hne : Γ ⊢[PRAAx] neg (monus k m ≐ zero) :=
    .impI ((Common.ne_of_lt hpos).wk.impE Prf.hyp0.eqSymm)
  exact (congrMul (eqb_of_ne hne) (.eqRefl _)).eqTrans (IPRA.zero_mul _)

/-! ## The `Q`-Pascal identity and remainder-sum induction -/

private theorem qDen_zero (Q m : PTm n) :
    Γ ⊢[PRAAx] qFactorial Q m ≐ qDen Q m zero * one := by
  unfold qDen
  ipra_rw [qFactorial_zero Q, monus_zero m]
  ipra_ring

private theorem qDen_self (Q m : PTm n) :
    Γ ⊢[PRAAx] qFactorial Q m ≐ qDen Q m m * one := by
  unfold qDen
  ipra_rw [monus_self m, qFactorial_zero Q]
  ipra_ring

private theorem qPascal_step {Q m j : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hj : Γ ⊢[PRAAx] lt j m)
    (h₁ : Γ ⊢[PRAAx] rem (qFactorial Q m) (qDen Q m j) ≐ zero)
    (h₂ : Γ ⊢[PRAAx] rem (qFactorial Q m) (qDen Q m (succ j)) ≐ zero) :
    Γ ⊢[PRAAx] qFactorial Q (succ m) ≐
      qDen Q (succ m) (succ j) *
        (qBinomRaw Q m (succ j) + pw Q (monus m j) * qBinomRaw Q m j) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans Common.one_le_two hQ
  have e₁ := eq_of_rem_zero (qDen_pos hQ m j) h₁
  have e₂ := eq_of_rem_zero (qDen_pos hQ m (succ j)) h₂
  let d := monus m (succ j)
  have wn : Γ ⊢[PRAAx] m ≐ succ j + d := eq_add_of_le hj
  have hmj : Γ ⊢[PRAAx] monus m j ≐ succ d :=
    (congrMonus (wn.eqTrans ((succ_add j d).eqTrans (add_succ j d).eqSymm)) (.eqRefl j)).eqTrans
      (add_monus' (succ d) j)
  have hsm : Γ ⊢[PRAAx] succ m ≐ succ j + succ d :=
    (congrSucc wn).eqTrans (add_succ (succ j) d).eqSymm
  have g₁ : Γ ⊢[PRAAx] qFactorial Q (monus m j) ≐ qFactorial Q (succ d) :=
    qFactorial_congr (.eqRefl Q) hmj
  have g₂ : Γ ⊢[PRAAx] qFactorial Q (monus (succ m) (succ j)) ≐ qFactorial Q (succ d) :=
    qFactorial_congr (.eqRefl Q) ((succ_monus_succ m j).eqTrans hmj)
  have gp : Γ ⊢[PRAAx] pw Q (monus m j) ≐ pw Q (succ d) :=
    congrAp2 powF hmj (.eqRefl Q)
  have pSn : Γ ⊢[PRAAx] pw Q (succ m) ≐ one + monus (pw Q (succ m)) one :=
    eq_add_of_le (pw_one_le hQ1 (succ m))
  have pSj : Γ ⊢[PRAAx] pw Q (succ j) ≐ one + monus (pw Q (succ j)) one :=
    eq_add_of_le (pw_one_le hQ1 (succ j))
  have pSd : Γ ⊢[PRAAx] pw Q (succ d) ≐ one + monus (pw Q (succ d)) one :=
    eq_add_of_le (pw_one_le hQ1 (succ d))
  have pSplit : Γ ⊢[PRAAx] pw Q (succ m) ≐ pw Q (succ j) * pw Q (succ d) :=
    (congrAp2 powF hsm (.eqRefl Q)).eqTrans (pw_add Q (succ j) (succ d))
  have fSn := qFactorial_succ (Γ := Γ) Q m
  have fSj := qFactorial_succ (Γ := Γ) Q j
  have fSd := qFactorial_succ (Γ := Γ) Q d
  refine withEq e₁ fun n1 => withEq e₂ fun n2 =>
    withEq fSn fun nSn => withEq fSj fun nSj => withEq fSd fun nSd =>
    withEq g₁ fun ng1 => withEq g₂ fun ng2 => withEq gp fun ngp =>
    withEq pSn fun npSn => withEq pSj fun npSj => withEq pSd fun npSd =>
    withEq pSplit fun npSp => ?_
  apply deriveNat
  dsimp only [qDen, qBinomRaw, d] at *
  ipra_simps
  rw [ng1, nSd] at n1
  rw [ng2, ngp, nSn, nSj, nSd]
  rw [nSj] at n2
  set Pd := Groth.ι (IPRA.Q.mk Γ (pw Q (monus m j.succ).succ))
  set X := Groth.ι (IPRA.Q.mk Γ (monus (pw Q j.succ) one))
  set Y := Groth.ι (IPRA.Q.mk Γ (monus (pw Q (monus m j.succ).succ) one))
  set Z := Groth.ι (IPRA.Q.mk Γ (monus (pw Q m.succ) one))
  have hZ : Z = Y + Pd * X := by
    linear_combination -npSn + npSp + Pd * npSj + npSd
  rw [hZ]
  linear_combination Y * n2 + Pd * X * n1

private def qRemBody : PTm 2 :=
  let Q := fstT (var 1)
  let m := sndT (var 1)
  rem (qFactorial Q m) (qDen Q m (var 0))

private theorem qRemBody_at (Q m k : PTm n) :
    Γ ⊢[PRAAx] inst2 qRemBody k (pairT Q m) ≐ rem (qFactorial Q m) (qDen Q m k) := by
  ipra_eval [qRemBody, subst_qFactorial, subst_qDen, rem, subst_ap2]

private def qRemSum (Q m : PTm n) : PTm n :=
  ap2 (sumF qRemBody) (succ m) (pairT Q m)

ipra_subst qRemSum [subst_ap2, subst_pairT]

private theorem qRemSum_zero {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m : PTm n) :
    Γ ⊢[PRAAx] qRemSum Q m ≐ zero := by
  ipra_induct m using [subst_qRemSum]
  · unfold qRemSum
    refine (sum_singleton qRemBody (pairT Q zero)).eqTrans ?_
    exact (qRemBody_at Q zero zero).eqTrans
      (rem_zero_of_eq (qDen_pos hQ zero zero) (qDen_zero Q zero))
  · ipra_step [ih] with [hQ] using [subst_qRemSum]
    let Q' : PTm (n + 1) := Syn.subst (fun i => var i.succ) Q
    let m₀ : PTm (n + 1) := var 0
    refine sum_zero_of_bounded qRemBody (pairT Q' (succ m₀)) (succ (succ m₀)) ?_
    ipra_enter [hk] with [hQ, ih] using [subst_qRemSum, subst_pairT, rem, subst_ap2]
    let Q'' := Syn.subst (fun i => var i.succ) Q'
    let m'' := Syn.subst (fun i => var i.succ) m₀
    let k : PTm (n + 2) := var 0
    refine (qRemBody_at Q'' (succ m'') k).eqTrans ?_
    ipra_cases (zero_or_succ k) as [kz, kpos] with [hQ, ih, hk]
    · refine (congrAp2 remF (.eqRefl _) (qDen_congr kz)).eqTrans ?_
      exact rem_zero_of_eq (qDen_pos hQ (succ m'') zero) (qDen_zero Q'' (succ m''))
    · let j := pred k
      have hjm :=
        (succ_monus_succ j m'').eqSymm.eqTrans
          ((succ_monus_succ (succ j) (succ m'')).eqSymm.eqTrans
            ((congrMonus (congrSucc kpos.eqSymm) (.eqRefl _)).eqTrans hk))
      refine (congrAp2 remF (.eqRefl _) (qDen_congr kpos)).eqTrans ?_
      ipra_cases (lt_or_eq_of_le hjm) as [hj_lt, hj_eq] with [hQ, ih]
      · have hj1 := le_trans hj_lt (le_succ_self m'')
        have hj2 := Order.succ_le_succ hj_lt
        have r1 := (qRemBody_at Q'' m'' j).eqSymm.eqTrans (sum_zero_elim qRemBody ih hj1)
        have r2 := (qRemBody_at Q'' m'' (succ j)).eqSymm.eqTrans (sum_zero_elim qRemBody ih hj2)
        exact rem_zero_of_eq (qDen_pos hQ (succ m'') (succ j)) (qPascal_step hQ hj_lt r1 r2)
      · refine (congrAp2 remF (.eqRefl _) (qDen_congr (congrSucc hj_eq))).eqTrans ?_
        exact rem_zero_of_eq (qDen_pos hQ (succ m'') (succ m'')) (qDen_self Q'' (succ m''))

theorem qBinom_rem_zero {Q m k : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] rem (qFactorial Q m) (qDen Q m k) ≐ zero :=
  (qRemBody_at Q m k).eqSymm.eqTrans
    (sum_zero_elim qRemBody (qRemSum_zero hQ m) ((succ_monus_succ k m).eqTrans hkm))

/-! ## Public identities for `qBinom` and `qFactorial` -/

/-- Exact `Q`-factorial factorization for `Q ≥ 1` and `k ≤ m`:
`qFactorial Q m ≐ qDen Q m k * qBinom Q m k`. -/
theorem qBinom_spec {Q m k : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] qFactorial Q m ≐ qDen Q m k * qBinom Q m k := by
  ipra_cases (lt_or_le Q two) as [hlt2, hQ2] with [hQ, hkm]
  · have hle1 : lt Q two :: Γ ⊢[PRAAx] le Q one := by ipra_le sl hlt2
    have hQ_eq1 : lt Q two :: Γ ⊢[PRAAx] Q ≐ one := le_antisymm hle1 hQ
    ipra_cases (zero_or_succ m) as [mz, mpos] with [hQ_eq1, hkm]
    · have kz : (m ≐ zero) :: lt Q two :: Γ ⊢[PRAAx] k ≐ zero :=
        le_antisymm (le_congr (.eqRefl k) mz hkm) (zero_le k)
      have qf0 := (qFactorial_congr (.eqRefl Q) mz).eqTrans (qFactorial_zero Q)
      have qd0 : (m ≐ zero) :: lt Q two :: Γ ⊢[PRAAx] qDen Q m k ≐ one := by
        unfold qDen
        have mkz := (congrMonus mz kz).eqTrans (monus_zero zero)
        ipra_rw [qFactorial_congr (.eqRefl Q) kz, qFactorial_congr (.eqRefl Q) mkz,
          qFactorial_zero Q]
        exact one_mul one
      have qb0 : (m ≐ zero) :: lt Q two :: Γ ⊢[PRAAx] qBinom Q m k ≐ one :=
        (qBinom_eq_raw hkm).eqTrans
          (quo_of_eq (Common.pos_of_one_le (le_congr (.eqRefl one) qd0.eqSymm (le_refl one)))
            (qf0.eqTrans ((Common.mul_one_right one).eqSymm.eqTrans
              (congrMul qd0.eqSymm (.eqRefl one)))))
      ipra_rw [qf0, qd0, qb0]
      exact (one_mul one).eqSymm
    · have hm1 := Common.one_le_of_pos mpos
      have lhs0 := qFactorial_base_one hQ_eq1 hm1
      ipra_cases (zero_or_succ k) as [kz, kpos] with [hQ_eq1, hm1, lhs0]
      · have hmk1 :=
          le_congr (.eqRefl one) ((congrMonus (.eqRefl m) kz).eqTrans (monus_zero m)).eqSymm hm1
        have rhs0 : (k ≐ zero) :: (m ≐ succ (pred m)) :: lt Q two :: Γ ⊢[PRAAx]
            qDen Q m k * qBinom Q m k ≐ zero := by
          unfold qDen
          ipra_rw [qFactorial_base_one hQ_eq1 hmk1]
          ipra_ring
        exact lhs0.eqTrans rhs0.eqSymm
      · have hk1 := Common.one_le_of_pos kpos
        have rhs0 : (k ≐ succ (pred k)) :: (m ≐ succ (pred m)) :: lt Q two :: Γ ⊢[PRAAx]
            qDen Q m k * qBinom Q m k ≐ zero := by
          unfold qDen
          ipra_rw [qFactorial_base_one hQ_eq1 hk1]
          ipra_ring
        exact lhs0.eqTrans rhs0.eqSymm
  · exact (eq_of_rem_zero (qDen_pos hQ2 m k) (qBinom_rem_zero hQ2 hkm)).eqTrans
      (congrMul (.eqRefl _) (qBinom_eq_raw hkm).eqSymm)

/-- Symmetric `d + e` form: `qFactorial Q d * qFactorial Q e * qBinom Q (d + e) d ≐ qFactorial Q (d + e)`
for every `Q ≥ 1`. -/
theorem qBinom_add_mul {Q : PTm n} (hQ : Γ ⊢[PRAAx] le one Q) (d e : PTm n) :
    Γ ⊢[PRAAx] qFactorial Q d * qFactorial Q e * qBinom Q (d + e) d ≐ qFactorial Q (d + e) := by
  have hd_le : Γ ⊢[PRAAx] le d (d + e) := le_add_right d e
  have hsub : Γ ⊢[PRAAx] monus (d + e) d ≐ e := add_monus' e d
  have hspec := qBinom_spec hQ hd_le
  unfold qDen at hspec
  exact (congrMul (congrMul (.eqRefl _) (qFactorial_congr (.eqRefl Q) hsub).eqSymm)
    (.eqRefl _)).eqTrans hspec.eqSymm

theorem qBinom_zero_right {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m : PTm n) :
    Γ ⊢[PRAAx] qBinom Q m zero ≐ one :=
  (qBinom_eq_raw (zero_le m)).eqTrans (quo_of_eq (qDen_pos hQ m zero) (qDen_zero Q m))

theorem qBinom_self {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m : PTm n) :
    Γ ⊢[PRAAx] qBinom Q m m ≐ one :=
  (qBinom_eq_raw (le_refl m)).eqTrans (quo_of_eq (qDen_pos hQ m m) (qDen_self Q m))

/-- The Gaussian binomial recurrence (`single_place_packets.md` line 99 & item 2),
valid unconditionally for all `m, j` when `Q ≥ 2`:
`[m + 1 choose j + 1]_Q = [m choose j + 1]_Q + Q^{m ∸ j} · [m choose j]_Q`. -/
theorem qBinom_recurrence {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m j : PTm n) :
    Γ ⊢[PRAAx] qBinom Q (succ m) (succ j) ≐
      qBinom Q m (succ j) + pw Q (monus m j) * qBinom Q m j := by
  ipra_cases (lt_or_le m j) as [hgt, hjm] with [hQ]
  · have hgt_ss : lt m j :: Γ ⊢[PRAAx] lt (succ m) (succ j) := Order.succ_le_succ hgt
    have hgt_s : lt m j :: Γ ⊢[PRAAx] lt m (succ j) := le_trans hgt (le_succ_self j)
    ipra_rw [qBinom_gt_zero Q hgt_ss, qBinom_gt_zero Q hgt_s, qBinom_gt_zero Q hgt]
    ipra_ring
  · ipra_cases (lt_or_eq_of_le hjm) as [hj_lt, hj_eq] with [hQ]
    · have hs_le := Order.succ_le_succ (le_of_lt hj_lt)
      have hraw := quo_of_eq (qDen_pos hQ (succ m) (succ j))
        (qPascal_step hQ hj_lt (qBinom_rem_zero hQ (le_of_lt hj_lt)) (qBinom_rem_zero hQ hj_lt))
      refine (qBinom_eq_raw hs_le).eqTrans (hraw.eqTrans ?_)
      exact congrAdd (qBinom_eq_raw hj_lt).eqSymm
        (congrMul (.eqRefl _) (qBinom_eq_raw (le_of_lt hj_lt)).eqSymm)
    · have hgt_s : (j ≐ m) :: le j m :: Γ ⊢[PRAAx] lt m (succ j) :=
        lt_congr (.eqRefl m) (congrSucc hj_eq).eqSymm (le_refl (succ m))
      have hm_sub : (j ≐ m) :: le j m :: Γ ⊢[PRAAx] monus m j ≐ zero :=
        (congrMonus (.eqRefl m) hj_eq).eqTrans (monus_self m)
      have lhs1 : (j ≐ m) :: le j m :: Γ ⊢[PRAAx] qBinom Q (succ m) (succ j) ≐ one :=
        (congrMul (Common.congrEqb (congrMonus (congrSucc hj_eq) (.eqRefl _)) (.eqRefl zero))
          (congrAp2 quoF (.eqRefl _) (qDen_congr (congrSucc hj_eq)))).eqTrans
          (qBinom_self hQ (succ m))
      have rhs_j : (j ≐ m) :: le j m :: Γ ⊢[PRAAx] qBinom Q m j ≐ one :=
        (congrMul (Common.congrEqb (congrMonus hj_eq (.eqRefl _)) (.eqRefl zero))
          (congrAp2 quoF (.eqRefl _) (qDen_congr hj_eq))).eqTrans
          (qBinom_self hQ m)
      ipra_rw [lhs1, qBinom_gt_zero Q hgt_s, rhs_j, congrAp2 powF hm_sub (.eqRefl Q), pw_zero Q]
      ipra_ring

theorem qBinom_pos {Q m k : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] le one (qBinom Q m k) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans Common.one_le_two hQ
  have hspec := qBinom_spec hQ1 hkm
  ipra_cases (zero_or_succ (qBinom Q m k)) as [hz, hpos] with [hQ, hspec]
  · have h0 := hspec.eqTrans ((congrMul (.eqRefl _) hz).eqTrans (IPRA.mul_zero _))
    have bad := le_congr (.eqRefl one) h0 (qFactorial_pos hQ m)
    exact .botE _ ((Common.ne_of_lt bad).impE (.eqRefl zero))
  · exact Common.one_le_of_pos hpos

#print axioms qFactorial_zero
#print axioms qFactorial_succ
#print axioms qFactorial_last
#print axioms qFactorial_pos
#print axioms qBinom_gt_zero
#print axioms qBinom_spec
#print axioms qBinom_add_mul
#print axioms qBinom_zero_right
#print axioms qBinom_self
#print axioms qBinom_recurrence
#print axioms qBinom_pos

end LeanProofs.IPRA.Combinatorics.GaussianBinomial
