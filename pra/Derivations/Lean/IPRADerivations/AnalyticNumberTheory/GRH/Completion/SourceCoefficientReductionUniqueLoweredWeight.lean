import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMoveCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueFilling

/-!
# The weight of the lowered buffer

The column-lowering operator `F = Σ_a x_{a,k+1} ∂/∂x_{a,k}` over the rows `a < q` of the colour `τ`
(`SourceCoefficientReductionUniqueLowering`) replaces one variable of the column `k` by a variable
of the column `k + 1`. So it lowers the multiplicity
`colourDigits b Rc τ k q e = Σ_{a < q} eqb Rc[a] τ · dg b (pairT a k) e` of the column `k` by one and
raises the multiplicity of the column `k + 1` by one.

`leveled Y N b Rc τ k q m λ μ` is the bounded formula: at every degree `e ≤ N` with a nonzero
coefficient of the buffer `Y`,

    colourDigits b Rc τ k q e + m ≐ λ   and   colourDigits b Rc τ (k + 1) q e ≐ μ + m.

For `m = 0` this is condition (W) for the columns `k` and `k + 1` with the weights `λ` and `μ`; a
buffer obtained from one of the weights `λ`, `μ` by `m` applications of `F` is `leveled` at `m`.

Proved, for arbitrary terms in an arbitrary context, at a positive radix:

* `lowering_sum_leveled`: if `Y` is `leveled` at `m`, every degree `d` with
  `loweringSum Y N b Rc τ k q d` not zero satisfies the two equations at `m + 1`;
* `lowered_leveled`: if `Y` is `leveled` at `m`, the buffer `loweredRow Y N L b Rc τ k q` is
  `leveled` at `m + 1`;
* `leveled_null`: a buffer that is `leveled` at some `m > λ` has no nonzero coefficient.

So `m` applications of `F` to a buffer of the weights `λ`, `μ` give a buffer without coefficients as
soon as `m > λ`. The statements are unconditional; no bound on the digits is needed, because a
summand of `loweringSum` that reads a degree after a carry has the digit scalar zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueLoweredWeight

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiLowAddress (agreeExcept sum_single_change)
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueLowering
open SourceCoefficientReductionUniqueMoveCells (shiftOf label_ne lowering_term_digit_zero)
open SourceCoefficientReductionUniqueWeight
  (digitTerm subst_digitTerm digitData subst_digitData digitBody digit_body_at colourDigits subst_colourDigits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The level of a buffer -/

/-- At every degree `e ≤ N` with a nonzero coefficient of `Y`, the multiplicity of the column `k`
plus `m` is `λ`, and the multiplicity of the column `k + 1` is `μ + m`. -/
def leveled (Y N b Rc τ k q m lam mu : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    neg (exponentCoefficient (Syn.shift Y) (Syn.shift N) (var 0) ≐ qzero) ⟶
    ((colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q) (var 0) + Syn.shift m ≐
        Syn.shift lam) ⋏
      (colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (succ (Syn.shift k)) (Syn.shift q) (var 0) ≐
        Syn.shift mu + Syn.shift m)))

ipra_subst leveled [subst_up_shift', subst_lt, subst_neg, subst_exponentCoefficient, subst_qzero,
  subst_colourDigits, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-- Read the level at a degree with a nonzero coefficient. -/
theorem leveled_at (Y N b Rc τ k q m lam mu e : PTm n) (h : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient Y N e ≐ qzero)) :
    Γ ⊢[PRAAx] (colourDigits b Rc τ k q e + m ≐ lam) ⋏ (colourDigits b Rc τ (succ k) q e ≐ mu + m) := by
  have he : Γ ⊢[PRAAx] lt e (succ N) :=
    .orE (lt_or_le N e) (.botE _ (.impE hx.wk (exponent_outside Y N e Prf.hyp0)))
      (Order.lt_succ_of_le Prf.hyp0)
  ipra_elim h at e with [he, hx] using [leveled, subst_neg, subst_exponentCoefficient, subst_qzero,
    subst_colourDigits, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-! ## The multiplicities after a legitimate lowering of one row -/

section Move

variable (b Rc τ k q d a : PTm n)

private theorem other_terms (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d)) (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b) :
    Γ ⊢[PRAAx] agreeExcept digitBody digitBody (digitData b Rc τ j (monus d (shiftOf b k a)))
      (digitData b Rc τ j d) q a := by
  unfold agreeExcept
  ipra_enter [hr, hne] with [hb, hβ, hα] using [subst_digitData, subst_lt, PTm.subst_monus, subst_moveShift,
    subst_pairT, ConciseIPRA.PTm.subst_succ, PTm.subst_pred, dg, pw, subst_ap2]
  exact (digit_body_at _ _ _ _ _ (var 0)).eqTrans
    ((congrMul (.eqRefl _)
      (minus_move_other _ (pairT (Syn.shift a) (Syn.shift k)) (pairT (Syn.shift a) (succ (Syn.shift k))) _
        (pairT (var 0) (Syn.shift j)) hb (label_lt _ _) hβ hα (label_ne _ _ _ _ hne) (label_ne _ _ _ _ hne))).eqTrans
      (digit_body_at _ _ _ _ _ (var 0)).eqSymm)

/-- After a legitimate lowering of a row of the colour `τ`, the multiplicity of the column `k` has
grown by one. -/
theorem lowered_column (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (ha : Γ ⊢[PRAAx] lt a q)
    (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ) (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d))
    (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b) :
    Γ ⊢[PRAAx] colourDigits b Rc τ k q (monus d (shiftOf b k a)) ≐ succ (colourDigits b Rc τ k q d) := by
  have change : Γ ⊢[PRAAx] colourDigits b Rc τ k q (monus d (shiftOf b k a)) +
        inst2 digitBody a (digitData b Rc τ k d) ≐
      colourDigits b Rc τ k q d + inst2 digitBody a (digitData b Rc τ k (monus d (shiftOf b k a))) :=
    sum_single_change digitBody digitBody (digitData b Rc τ k (monus d (shiftOf b k a)))
      (digitData b Rc τ k d) q a ha (other_terms b Rc τ k q d a k hb hβ hα)
  have unit (x : PTm n) : Γ ⊢[PRAAx] eqb (entry Rc a) τ * x ≐ x :=
    (congrMul (eqb_of_eq hc) (.eqRefl x)).eqTrans (one_mul x)
  have after : Γ ⊢[PRAAx] inst2 digitBody a (digitData b Rc τ k (monus d (shiftOf b k a))) ≐
      succ (dg b (pairT a k) d) :=
    (digit_body_at b Rc τ k _ a).eqTrans
      ((unit _).eqTrans (minus_move_lo b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hβ hα))
  have before : Γ ⊢[PRAAx] inst2 digitBody a (digitData b Rc τ k d) ≐ dg b (pairT a k) d :=
    (digit_body_at b Rc τ k d a).eqTrans (unit _)
  refine add_right_cancel (c := dg b (pairT a k) d) ?_
  ipra_lc natEq change + natEq after - natEq before

/-- After a legitimate lowering of a row of the colour `τ`, the multiplicity of the column `k + 1`
has dropped by one. -/
theorem lowered_next_column (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (ha : Γ ⊢[PRAAx] lt a q)
    (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ) (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d))
    (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b) :
    Γ ⊢[PRAAx] colourDigits b Rc τ (succ k) q d ≐
      succ (colourDigits b Rc τ (succ k) q (monus d (shiftOf b k a))) := by
  have change : Γ ⊢[PRAAx] colourDigits b Rc τ (succ k) q (monus d (shiftOf b k a)) +
        inst2 digitBody a (digitData b Rc τ (succ k) d) ≐
      colourDigits b Rc τ (succ k) q d +
        inst2 digitBody a (digitData b Rc τ (succ k) (monus d (shiftOf b k a))) :=
    sum_single_change digitBody digitBody (digitData b Rc τ (succ k) (monus d (shiftOf b k a)))
      (digitData b Rc τ (succ k) d) q a ha (other_terms b Rc τ k q d a (succ k) hb hβ hα)
  have unit (x : PTm n) : Γ ⊢[PRAAx] eqb (entry Rc a) τ * x ≐ x :=
    (congrMul (eqb_of_eq hc) (.eqRefl x)).eqTrans (one_mul x)
  have after : Γ ⊢[PRAAx] succ (inst2 digitBody a (digitData b Rc τ (succ k) (monus d (shiftOf b k a)))) ≐
      dg b (pairT a (succ k)) d :=
    (congrSucc ((digit_body_at b Rc τ (succ k) _ a).eqTrans (unit _))).eqTrans
      (minus_move_hi b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hβ hα)
  have before : Γ ⊢[PRAAx] inst2 digitBody a (digitData b Rc τ (succ k) d) ≐ dg b (pairT a (succ k)) d :=
    (digit_body_at b Rc τ (succ k) d a).eqTrans (unit _)
  refine add_right_cancel (c := inst2 digitBody a (digitData b Rc τ (succ k) (monus d (shiftOf b k a)))) ?_
  ipra_lc -natEq change + natEq before - natEq after

end Move

/-! ## The level of the lowering sum -/

section Level

variable (Y N b Rc τ k q m lam mu d : PTm n)

/-- A nonzero summand of the lowering sum at `d` gives the two equations at the level `m + 1`. -/
private theorem term_level (a : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu) (ha : Γ ⊢[PRAAx] lt a q)
    (live : Γ ⊢[PRAAx] neg (loweringTerm Y N b Rc τ k d a ≐ qzero)) :
    Γ ⊢[PRAAx] (colourDigits b Rc τ k q d + succ m ≐ lam) ⋏
      (colourDigits b Rc τ (succ k) q d ≐ mu + succ m) := by
  have hc : Γ ⊢[PRAAx] entry Rc a ≐ τ :=
    .orE (eq_or_ne (entry Rc a) τ) Prf.hyp0
      (.botE _ (.impE live.wk (lowering_term_other_colour Y N b Rc τ k d a Prf.hyp0)))
  have hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d) :=
    .orE (lt_or_le zero (dg b (pairT a (succ k)) d)) Prf.hyp0
      (.botE _ (.impE live.wk (lowering_term_absent Y N b Rc τ k d a (le_antisymm Prf.hyp0 (zero_le _)))))
  have hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b :=
    .orE (lt_or_eq_of_le (digit_lt b (pairT a k) d hb)) Prf.hyp0
      (.botE _ (.impE live.wk (lowering_term_digit_zero Y N b Rc τ k d a
        (minus_move_carry b (pairT a k) (pairT a (succ k)) d hb.wk (label_lt a k) hβ.wk Prf.hyp0))))
  have hY : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus d (shiftOf b k a)) ≐ qzero) :=
    .impI (.impE live.wk (lowering_term_null Y N b Rc τ k d a Prf.hyp0))
  have source := leveled_at Y N b Rc τ k q m lam mu _ level hY
  have first := lowered_column b Rc τ k q d a hb ha hc hβ hα
  have second := lowered_next_column b Rc τ k q d a hb ha hc hβ hα
  refine .andI ?_ ?_
  · ipra_lc natEq source.andE₁ - natEq first
  · ipra_lc natEq second + natEq source.andE₂

private theorem term_dead (a : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu) (ha : Γ ⊢[PRAAx] lt a q)
    (miss : Γ ⊢[PRAAx] neg ((colourDigits b Rc τ k q d + succ m ≐ lam) ⋏
      (colourDigits b Rc τ (succ k) q d ≐ mu + succ m))) :
    Γ ⊢[PRAAx] loweringTerm Y N b Rc τ k d a ≐ qzero :=
  .orE (eq_or_ne (loweringTerm Y N b Rc τ k d a) qzero) Prf.hyp0
    (.botE _ (.impE miss.wk (term_level Y N b Rc τ k q m lam mu d a hb.wk level.wk ha.wk Prf.hyp0)))

/-- If `Y` is leveled at `m`, a degree at which the lowering sum is not zero satisfies the two
equations at the level `m + 1`. -/
theorem lowering_sum_leveled (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu)
    (live : Γ ⊢[PRAAx] neg (loweringSum Y N b Rc τ k q d ≐ qzero)) :
    Γ ⊢[PRAAx] (colourDigits b Rc τ k q d + succ m ≐ lam) ⋏
      (colourDigits b Rc τ (succ k) q d ≐ mu + succ m) := by
  refine .orE (eq_or_ne (colourDigits b Rc τ k q d + succ m) lam) ?_ ?_
  · refine .orE (eq_or_ne (colourDigits b Rc τ (succ k) q d) (mu + succ m)) (.andI Prf.hyp1 Prf.hyp0) ?_
    refine .botE _ (.impE live.wk.wk (sum_zero_of_terms loweringBody q _ ?_))
    have miss : neg (colourDigits b Rc τ (succ k) q d ≐ mu + succ m) ::
        (colourDigits b Rc τ k q d + succ m ≐ lam) :: Γ ⊢[PRAAx]
        neg ((colourDigits b Rc τ k q d + succ m ≐ lam) ⋏ (colourDigits b Rc τ (succ k) q d ≐ mu + succ m)) :=
      .impI (.impE Prf.hyp1 Prf.hyp0.andE₂)
    have hb' : neg (colourDigits b Rc τ (succ k) q d ≐ mu + succ m) ::
        (colourDigits b Rc τ k q d + succ m ≐ lam) :: Γ ⊢[PRAAx] b ≐ succ (pred b) := hb.wk.wk
    have level' : neg (colourDigits b Rc τ (succ k) q d ≐ mu + succ m) ::
        (colourDigits b Rc τ k q d + succ m ≐ lam) :: Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu := level.wk.wk
    unfold zeroTerms
    ipra_enter [ha] with [hb', level', miss] using [subst_leveled, subst_loweringData, subst_colourDigits,
      subst_neg, PTm.subst_add, ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
    exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
      (term_dead _ _ _ _ _ _ _ _ _ _ _ (var 0) hb' level' ha miss)
  · refine .botE _ (.impE live.wk (sum_zero_of_terms loweringBody q _ ?_))
    have miss : neg (colourDigits b Rc τ k q d + succ m ≐ lam) :: Γ ⊢[PRAAx]
        neg ((colourDigits b Rc τ k q d + succ m ≐ lam) ⋏ (colourDigits b Rc τ (succ k) q d ≐ mu + succ m)) :=
      .impI (.impE Prf.hyp1 Prf.hyp0.andE₁)
    have hb' : neg (colourDigits b Rc τ k q d + succ m ≐ lam) :: Γ ⊢[PRAAx] b ≐ succ (pred b) := hb.wk
    have level' : neg (colourDigits b Rc τ k q d + succ m ≐ lam) :: Γ ⊢[PRAAx]
        leveled Y N b Rc τ k q m lam mu := level.wk
    unfold zeroTerms
    ipra_enter [ha] with [hb', level', miss] using [subst_leveled, subst_loweringData, subst_colourDigits,
      subst_neg, PTm.subst_add, ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
    exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
      (term_dead _ _ _ _ _ _ _ _ _ _ _ (var 0) hb' level' ha miss)

end Level

/-! ## The lowered buffer -/

private theorem lowered_level_at (Y N L b Rc τ k q m lam mu e : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu) (he : Γ ⊢[PRAAx] lt e (succ L))
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient (loweredRow Y N L b Rc τ k q) L e ≐ qzero)) :
    Γ ⊢[PRAAx] (colourDigits b Rc τ k q e + succ m ≐ lam) ⋏
      (colourDigits b Rc τ (succ k) q e ≐ mu + succ m) :=
  lowering_sum_leveled Y N b Rc τ k q m lam mu e hb level
    (.impI (.impE hx.wk
      ((lowered_row_inside Y N L b Rc τ k q e (Order.le_of_lt_succ he)).wk.eqTrans Prf.hyp0)))

/-- If `Y` is leveled at `m`, the lowered buffer is leveled at `m + 1`. -/
theorem lowered_leveled (Y N L b Rc τ k q m lam mu : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu) :
    Γ ⊢[PRAAx] leveled (loweredRow Y N L b Rc τ k q) L b Rc τ k q (succ m) lam mu := by
  unfold leveled
  ipra_enter [he, hx] with [hb, level] using [subst_leveled, subst_loweredRow, subst_neg,
    subst_exponentCoefficient, subst_qzero, subst_colourDigits, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
    PTm.subst_pred]
  exact lowered_level_at _ _ _ _ _ _ _ _ _ _ _ (var 0) hb level he hx

/-! ## Buffers above the weight -/

/-- A buffer that is leveled at some `m > λ` has no nonzero coefficient. -/
theorem leveled_null (Y N b Rc τ k q m lam mu e : PTm n) (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu)
    (hm : Γ ⊢[PRAAx] lt lam m) : Γ ⊢[PRAAx] exponentCoefficient Y N e ≐ qzero := by
  refine .orE (eq_or_ne (exponentCoefficient Y N e) qzero) Prf.hyp0 ?_
  have source := (leveled_at Y N b Rc τ k q m lam mu e level.wk Prf.hyp0).andE₁
  exact lt_irrefl lam _ (lt_of_lt_of_le hm.wk (le_congr (.eqRefl m) source (le_add_left m _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueLoweredWeight
