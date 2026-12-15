import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootDegreeBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.DegreeReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.DivisionReading

/-!
# `rootDegree` for `k ≥ 2`, part 2: the upper bound `rootDegree(m, 0, 0, 1, p, k) ≤ gcd(m, p^k − 1)`

For `p` passing the prime test, `p ≥ 2`, `k ≥ 1`, `m ≥ 1` and `g = gcd(m, p^k − 1)`,

    factorSum(p, k, m, p ∸ 1) ≤ factorSum(p, k, g, p ∸ 1) ≤ g          (`factor_sum_gcd_le`),

hence `rootDegree(m, 0, 0, 1, p, k) ≤ gcd(m, p^k − 1)` (`root_degree_le_gcd`).

The packet's sum runs over `t < d` and `a < p^{t+1}` with the term
`[t + 1 ∣ k] · (t + 1) · irred(p, t + 1, a) · divides(p, t + 1, a, d, w)`.

* Termwise: when the mask is `1` we have `k = (t + 1) c` (`mask_dvd`), and a term that is `1`
  for `X^m − 1` is a `valid` label, so it divides `X^g − 1` (`WordField.RootDegree.divides_gcd`,
  previous module). Hence each term for `m` is at most the term for `g` (`label_le`, `row_le`).
* The terms for `g` with `t ≥ g` vanish, because `divides` tests `t + 1 ≤ g` first (`row_vanish`).
  So the sum for `g` up to `m ≥ g` equals the sum up to `g` (`agg_extend`).
* `factorSum(p, k, g, p ∸ 1) ≤ g` is `GRH/Arithmetic/Polynomials/FactorBudget.factor_budget`.

The generic running-sum lemmas `agg_le_agg` (termwise comparison) and `agg_extend` (vanishing
tail) are proved here by bounded induction. The matching lower bound (equality, as for `k = 1` in
`GRH/Arithmetic/Polynomials/RootCount.root_degree_one`) is open.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Signum (sg)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Running sums: termwise comparison and a vanishing tail -/

/-- Termwise comparison of two running sums, the terms compared at a fresh counter below `J`. -/
theorem agg_le_agg {ctx ctx' : List String} {nm nm' : String} (b : E (nm :: ctx)) (b' : E (nm' :: ctx'))
    (w : Fin ctx.length → PTm k) (w' : Fin ctx'.length → PTm k) (J : PTm k)
    {ws : Fin ctx.length → PTm (k + 1)} {ws' : Fin ctx'.length → PTm (k + 1)}
    (hws : (fun i => Syn.shift (w i)) = ws) (hws' : (fun i => Syn.shift (w' i)) = ws')
    (h : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift J) ⟶
      le (bodyAt b (var 0) ws) (bodyAt b' (var 0) ws')) :
    Γ ⊢[PRAAx] le (aggAt .total b J w) (aggAt .total b' J w') := by
  subst hws hws'
  let P : Fm PTm (k + 1) := le (aggAt .total b (var 0) (fun i => Syn.shift (w i)))
    (aggAt .total b' (var 0) (fun i => Syn.shift (w' i)))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, subst_le, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact le_congr (agg_zero_total _ _).eqSymm (agg_zero_total _ _).eqSymm (le_refl zero)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, subst_le, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    exact .impI (le_congr (agg_sum_succ _ _ _).eqSymm (agg_sum_succ _ _ _).eqSymm
      (Common.add_le_add Prf.hyp1 (.impE h.wk.wk Prf.hyp0)))
  have hJ := qfIndUpTo (P := P) J (le_QF _ _) base step
  simpa only [P, subst_le, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hJ

/-- Terms vanishing from `g` on leave the running sum at its value at `g`. -/
theorem agg_extend {ctx : List String} {nm : String} (b : E (nm :: ctx)) (w : Fin ctx.length → PTm k)
    (g : PTm k) {J : PTm k} (hgJ : Γ ⊢[PRAAx] le g J) {ws : Fin ctx.length → PTm (k + 1)}
    (hws : (fun i => Syn.shift (w i)) = ws)
    (h : Γ.map Fm.shift ⊢[PRAAx] bodyAt b (Syn.shift g + var 0) ws ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total b J w ≐ aggAt .total b g w := by
  subst hws
  let P : Fm PTm (k + 1) := aggAt .total b (Syn.shift g + var 0) (fun i => Syn.shift (w i)) ≐
    aggAt .total b (Syn.shift g) (fun i => Syn.shift (w i))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, Fm.subst_eq, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact aggAt_bound_congr .total b w (add_zero g)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift (monus J g)) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, Fm.subst_eq, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    exact (aggAt_bound_congr .total b _ (add_succ _ _)).eqTrans ((agg_sum_succ b _ _).eqTrans
      ((congrAdd Prf.hyp1 h.wk.wk).eqTrans (add_zero _)))
  have hJ := qfIndUpTo (P := P) (monus J g) trivial base step
  simp only [P, Fm.subst_eq, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hJ
  exact (aggAt_bound_congr .total b w (eq_add_of_le hgJ)).eqTrans hJ

/-! ## The mask and the labels -/

/-- A mask equal to `1` gives `k = (t + 1) · c`. -/
theorem mask_dvd {W : Fin 4 → PTm k} {t : PTm k} (h : Γ ⊢[PRAAx] maskVal W t ≐ succ zero) :
    Γ ⊢[PRAAx] W 1 ≐ (t + num 1) * ap2 quotientR (W 1) (t + num 1) := by
  have hs : Γ ⊢[PRAAx] t + num 1 ≐ succ t := (succ_eq_add_one' (.eqRefl t)).eqSymm
  have hq := quotient_eq_at (W 1) hs
  have r0 : Γ ⊢[PRAAx] le (monus (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1))) (num 0) :=
    le_of_leBit_pos (one_le_left (one_le_of_eq_one h))
  have hle : Γ ⊢[PRAAx] le (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1)) :=
    le_antisymm r0 (zero_le _)
  have hge : Γ ⊢[PRAAx] le (ap2 quotientR (W 1) (t + num 1) * (t + num 1)) (W 1) :=
    le_congr (congrMul hq.eqSymm (.eqRefl _)) (.eqRefl _) (Division.quo_mul_le hs)
  exact (le_antisymm hle hge).eqTrans (mul_comm _ _)

/-- A counted label of `X^m − 1` is counted for `X^g − 1`. -/
theorem label_le {p K m e c a : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (he : Γ ⊢[PRAAx] le (succ zero) e) (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hK : Γ ⊢[PRAAx] K ≐ e * c)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] le (labelBit p e a m (monus p (succ zero)))
      (labelBit p e a (gcd m (monus (pw p K) (succ zero))) (monus p (succ zero))) := by
  refine .orE (bit_cases (labelBit_le_one p e a m (monus p (succ zero))))
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)) ?_
  have acc := labelBit_accepts (Prf.hyp0 : (labelBit p e a m (monus p (succ zero)) ≐ succ zero) :: Γ ⊢[PRAAx] _)
  have hirr : (labelBit p e a m (monus p (succ zero)) ≐ succ zero) :: Γ ⊢[PRAAx]
      app PacketPolynomial.irred (three p e a) ≐ succ zero :=
    le_antisymm (irred_le_one _ _ _) acc.andE₁
  have f : (labelBit p e a m (monus p (succ zero)) ≐ succ zero) :: Γ ⊢[PRAAx] WordField.valid p e a :=
    .andI hpc.wk (.andI he.wk (.andI ha.wk hirr))
  have hg := WordField.RootDegree.divides_gcd f hK.wk hm.wk acc.andE₂
  exact le_congr Prf.hyp0.eqSymm ((congrMul hirr hg).eqTrans (one_mul _)).eqSymm (le_refl _)

private theorem rd_subst_gcd {m : Nat} (σ : Fin k → PTm m) (a b : PTm k) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd, subst_ex2, ConciseIPRA.PTm.subst_succ]

private theorem rd_shf_gcd (a b : PTm k) :
    Syn.shift (gcd a b) = gcd (Syn.shift a) (Syn.shift b) :=
  rd_subst_gcd _ a b

private theorem rd_shf_monus (a b : PTm k) :
    Syn.shift (monus a b) = monus (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, PTm.subst_monus]

private theorem rd_shf_succ (a : PTm k) :
    Syn.shift (succ a) = succ (Syn.shift a) := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_succ]

private theorem rd_shf_zero :
    Syn.shift (zero : PTm k) = zero := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_zero]

private theorem rd_shf_num (n : Nat) :
    Syn.shift (num n : PTm k) = num n := by
  simp only [Syn.shift, PTm.subst_num]

private theorem rd_shf_ap1 (f : PR 1) (a : PTm k) :
    Syn.shift (ap1 f a) = ap1 f (Syn.shift a) := by
  simp only [Syn.shift, subst_ap1]

private theorem rd_shf_ap2 (f : PR 2) (a b : PTm k) :
    Syn.shift (ap2 f a b) = ap2 f (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]

private theorem rd_shf_mul (a b : PTm k) :
    Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  simp only [Syn.shift, PTm.subst_mul]

theorem shift_four_fun (a b c d : PTm k) :
    (fun i => Syn.shift (four a b c d i)) = four (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift d) := by
  funext i; fin_cases i <;> rfl

theorem shift_cases_four (t a b c d : PTm k) :
    (fun i : Fin 5 => Syn.shift (Fin.cases (motive := fun _ => PTm k) t (four a b c d) i)) =
      Fin.cases (Syn.shift t) (four (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift d)) := by
  funext i; fin_cases i <;> rfl

/-- One row of the packet's sum for `X^m − 1` is at most the row for `X^g − 1`. -/
theorem row_le {p K m t : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] le (fsVal (four p K m (monus p (succ zero))) t)
      (fsVal (four p K (gcd m (monus (pw p K) (succ zero))) (monus p (succ zero))) t) := by
  refine .orE (bit_cases (le_congr (.eqRefl _) (one_mul _)
    (Common.mul_le_mul (leBit_le_one _ _) (leBit_le_one _ _)) :
      Γ ⊢[PRAAx] le (maskVal (four p K m (monus p (succ zero))) t) (succ zero))) ?_ ?_
  · have z : (maskVal (four p K m (monus p (succ zero))) t ≐ zero) :: Γ ⊢[PRAAx]
        fsVal (four p K m (monus p (succ zero))) t ≐ zero :=
      (congrMul ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := (maskVal (four p K m (monus p (succ zero))) t ≐ succ zero) :: Γ
    have hK : Δ ⊢[PRAAx] K ≐ (t + num 1) * ap2 quotientR K (t + num 1) :=
      mask_dvd (W := four p K m (monus p (succ zero))) Prf.hyp0
    have he : Δ ⊢[PRAAx] le (succ zero) (t + num 1) :=
      le_congr (.eqRefl _) (succ_eq_add_one' (.eqRefl t)) (Order.succ_le_succ (zero_le t))
    have hws1 : (fun i : Fin 5 => Syn.shift (Fin.cases (motive := fun _ => PTm k) t
        (four p K m (monus p (succ zero))) i)) =
        Fin.cases (Syn.shift t) (four (Syn.shift p) (Syn.shift K) (Syn.shift m)
          (monus (Syn.shift p) (succ zero))) := by
      rw [shift_cases_four, rd_shf_monus, rd_shf_succ, rd_shf_zero]
    have hws2 : (fun i : Fin 5 => Syn.shift (Fin.cases (motive := fun _ => PTm k) t
        (four p K (gcd m (monus (pw p K) (succ zero))) (monus p (succ zero))) i)) =
        Fin.cases (Syn.shift t) (four (Syn.shift p) (Syn.shift K)
          (gcd (Syn.shift m) (monus (pw (Syn.shift p) (Syn.shift K)) (succ zero)))
          (monus (Syn.shift p) (succ zero))) := by
      simp only [shift_cases_four, rd_shf_gcd, rd_shf_monus, shf_pw, rd_shf_succ, rd_shf_zero]
    have hpc' : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
      have h0 := Order.shift_le (hpc.wk : Δ ⊢[PRAAx] _)
      rw [rd_shf_succ, rd_shf_zero, rd_shf_ap1] at h0; exact h0
    have he' : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift t + num 1) := by
      have h0 := Order.shift_le he
      rw [rd_shf_succ, rd_shf_zero, shf_add, rd_shf_num] at h0; exact h0
    have hK' : Δ.map Fm.shift ⊢[PRAAx] Syn.shift K ≐
        (Syn.shift t + num 1) * ap2 quotientR (Syn.shift K) (Syn.shift t + num 1) := by
      have h0 := Order.shift_eq hK
      rw [rd_shf_mul, rd_shf_ap2, shf_add, rd_shf_num] at h0; exact h0
    have hm' : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift m) := by
      have h0 := Order.shift_le (hm.wk : Δ ⊢[PRAAx] _)
      rw [rd_shf_succ, rd_shf_zero] at h0; exact h0
    -- The inner sums, termwise.
    have inner : Δ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (pw p (t + num 1))) ⟶
        le (bodyAt fsInner (var 0) (Fin.cases (Syn.shift t) (four (Syn.shift p) (Syn.shift K) (Syn.shift m)
            (monus (Syn.shift p) (succ zero)))))
          (bodyAt fsInner (var 0) (Fin.cases (Syn.shift t) (four (Syn.shift p) (Syn.shift K)
            (gcd (Syn.shift m) (monus (pw (Syn.shift p) (Syn.shift K)) (succ zero)))
            (monus (Syn.shift p) (succ zero))))) := by
      refine .impI (le_congr (readFsInner _ _).eqSymm (readFsInner _ _).eqSymm ?_)
      have ha : (lt (var 0) (Syn.shift (pw p (t + num 1))) :: Δ.map Fm.shift) ⊢[PRAAx]
          lt (var 0) (pw (Syn.shift p) (Syn.shift t + num 1)) :=
        lt_congr (.eqRefl _) (by rw [shf_pw, shf_add, rd_shf_num]; exact .eqRefl _) Prf.hyp0
      exact label_le hpc'.wk he'.wk ha hK'.wk hm'.wk
    have hin := agg_le_agg fsInner fsInner _ _ (pw p (t + num 1)) hws1 hws2 inner
    exact Common.mul_le_mul (le_refl _) hin

/-- The rows `t ≥ g` of the packet's sum for a monic of degree `g` vanish. -/
theorem row_vanish {p K g w t : PTm k} (hgt : Γ ⊢[PRAAx] le g t) :
    Γ ⊢[PRAAx] fsVal (four p K g w) t ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt g (t + num 1) :=
    le_congr (.eqRefl _) (succ_eq_add_one' (.eqRefl t)) (Order.succ_le_succ hgt)
  have hs : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift g) (Syn.shift t + num 1) := by
    have h0 := Order.shift_le hlt
    rw [rd_shf_succ, shf_add, rd_shf_num] at h0
    exact h0
  have h : Γ.map Fm.shift ⊢[PRAAx] bodyAt fsInner (Syn.shift zero + var 0)
      (Fin.cases (Syn.shift t) (four (Syn.shift p) (Syn.shift K) (Syn.shift g) (Syn.shift w))) ≐ zero := by
    refine (readFsInner _ _).eqTrans ?_
    have hd : Γ.map Fm.shift ⊢[PRAAx] app PacketPolynomial.divides
        (five (Syn.shift p) (Syn.shift t + num 1) (Syn.shift zero + var 0) (Syn.shift g) (Syn.shift w)) ≐ zero :=
      (readDivides _).eqTrans ((congrMul (leBit_of_lt hs) (.eqRefl _)).eqTrans (zero_mul _))
    exact (congrMul (.eqRefl _) hd).eqTrans (mul_zero _)
  have hin := (agg_extend fsInner _ zero (J := pw p (t + num 1)) (zero_le _)
    (shift_cases_four _ _ _ _ _) h).eqTrans (agg_zero_total _ _)
  exact (congrMul (.eqRefl _) hin).eqTrans (mul_zero _)

/-! ## The upper bound -/

/-- For `p` passing the prime test, `p ≥ 2`, `m ≥ 1`:
`factorSum(p, K, m, p ∸ 1) ≤ gcd(m, p^K − 1)`. -/
theorem factor_sum_gcd_le {p K m : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.factorSum (four p K m (monus p (succ zero))))
      (gcd m (monus (pw p K) (succ zero))) := by
  have hgpos : Γ ⊢[PRAAx] gcd m (monus (pw p K) (succ zero)) ≐
      succ (pred (gcd m (monus (pw p K) (succ zero)))) :=
    Foundations.ChineseRemainder.gcd_pos (Common.pos_of_one_le hm)
  have hg : Γ ⊢[PRAAx] le (succ zero) (gcd m (monus (pw p K) (succ zero))) := Common.one_le_of_pos hgpos
  have hgm : Γ ⊢[PRAAx] le (gcd m (monus (pw p K) (succ zero))) m :=
    DiophantineNumberTheory.Coprime.dvd_le' hgpos (Prf.andE₁ (gcd_dvd_at hgpos)) (Common.pos_of_one_le hm)
  have hws1 : (fun i : Fin 4 => Syn.shift (four p K m (monus p (succ zero)) i)) =
      four (Syn.shift p) (Syn.shift K) (Syn.shift m) (monus (Syn.shift p) (succ zero)) := by
    rw [shift_four_fun, rd_shf_monus, rd_shf_succ, rd_shf_zero]
  have hws2 : (fun i : Fin 4 => Syn.shift (four p K (gcd m (monus (pw p K) (succ zero)))
      (monus p (succ zero)) i)) =
      four (Syn.shift p) (Syn.shift K)
        (gcd (Syn.shift m) (monus (pw (Syn.shift p) (Syn.shift K)) (succ zero)))
        (monus (Syn.shift p) (succ zero)) := by
    simp only [shift_four_fun, rd_shf_gcd, rd_shf_monus, shf_pw, rd_shf_succ, rd_shf_zero]
  have hpc' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
    have h0 := Order.shift_le hpc
    rw [rd_shf_succ, rd_shf_zero, rd_shf_ap1] at h0; exact h0
  have hm' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift m) := by
    have h0 := Order.shift_le hm
    rw [rd_shf_succ, rd_shf_zero] at h0; exact h0
  have hrow : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift m) ⟶
      le (bodyAt fsBody (var 0) (four (Syn.shift p) (Syn.shift K) (Syn.shift m) (monus (Syn.shift p) (succ zero))))
        (bodyAt fsBody (var 0) (four (Syn.shift p) (Syn.shift K)
          (gcd (Syn.shift m) (monus (pw (Syn.shift p) (Syn.shift K)) (succ zero)))
          (monus (Syn.shift p) (succ zero)))) :=
    .impI (le_congr (readFs _ _).eqSymm (readFs _ _).eqSymm (row_le hpc'.wk hm'.wk))
  have h1 := agg_le_agg fsBody fsBody _ _ m hws1 hws2 hrow
  have hvan : Γ.map Fm.shift ⊢[PRAAx] bodyAt fsBody (Syn.shift (gcd m (monus (pw p K) (succ zero))) + var 0)
      (four (Syn.shift p) (Syn.shift K) (Syn.shift (gcd m (monus (pw p K) (succ zero))))
        (Syn.shift (monus p (succ zero)))) ≐ zero := by
    exact (readFs _ _).eqTrans (row_vanish (le_add_right _ _))
  have h2 := agg_extend fsBody _ _ hgm (shift_four_fun _ _ _ _) hvan
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p (gcd m (monus (pw p K) (succ zero)))) :=
    lt_of_lt_of_le (Common.monus_succ_lt p zero hp) (le_base_pw hg)
  have h3 := factor_budget (j := K) hp2 hpc hw
  refine le_congr (readAgg .total "t" fsBody (readVar _ _)).eqSymm (.eqRefl _) ?_
  exact le_trans h1 (le_congr h2.eqSymm (.eqRefl _)
    (le_congr (readAgg .total "t" fsBody (readVar _ _)) (.eqRefl _) h3))

/-- The packet form: `rootDegree(m, 0, 0, 1, p, k) ≤ gcd(m, p^k − 1)` for `k ≥ 1`. -/
theorem root_degree_le_gcd {p m K : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hK : Γ ⊢[PRAAx] le (succ zero) K) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.rootDegree (six m zero zero (succ zero) p K))
      (gcd m (monus (pw p K) (succ zero))) := by
  have hz : Γ ⊢[PRAAx] zeroBit K ≐ zero :=
    (congrMul (leBit_of_lt hK) (.eqRefl _)).eqTrans (zero_mul _)
  refine le_congr ((readRootDegree m p K).eqTrans ((ite_of_succ (leBit_of_le hp2)).eqTrans
    ((ite_of_zero hz).eqTrans (four_congr PacketPolynomial.factorSum (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (residue_eq m p hm hp2))))).eqSymm (.eqRefl _) ?_
  exact factor_sum_gcd_le hpc hp2 hm

#print axioms factor_sum_gcd_le
#print axioms root_degree_le_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
