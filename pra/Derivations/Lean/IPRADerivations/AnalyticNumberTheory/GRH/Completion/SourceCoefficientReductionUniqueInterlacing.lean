import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueRowCode

/-!
# The interlacing bound at a degree whose last row is the largest

Notation as in `SourceCoefficientReductionUniqueDescent`: `X` is a buffer of horizon `H` with canonical
coefficients, of the weights `λ`, `μ` in the columns `k`, `k + 1` of the rows below `q` of the colour
`τ`, killed by the column-raising derivation, with `λ + μ + 1 < b`.

`interlacing_bound`: let `u < q` be a row of the colour `τ`, let `k + 1 < L`, and let `e` be a degree with
a nonzero coefficient such that no degree with a nonzero coefficient has a larger code of the row `u`
(`SourceCoefficientReductionUniqueRowCode.rowCode`). Then

    dg b (pairT u k) e + μ ≤ λ.

The statement is for arbitrary terms in an arbitrary context.

The proof reads the coefficient of `F^m X` at the degree `e + m · δ_u`, `δ_u = b ^ (u, k+1) - b ^ (u, k)`,
for `m` up to `γ = dg b (pairT u k) e`.

* `iterate_row_bounded`: a degree `d` with a nonzero coefficient of `F^m X` has
  `rowCode u d + m · b ^ k ≤ rowCode u e + m · b ^ (k + 1)`, because one application of `F` raises the code
  of the row `u` by at most `b ^ (k + 1) - b ^ k`.
* `top_coefficient`: for `m ≤ γ` the coefficient of `F^m X` at `e + m · δ_u` is not zero. In the lowering
  sum at `e + (m + 1) · δ_u` a row `a ≠ u` reads `F^m X` at a degree whose code of the row `u` is above the
  bound; the row `u` gives `(γ - m)` times the coefficient of `F^m X` at `e + m · δ_u`.

For `λ < μ + γ` this contradicts `F^γ X = 0` (`iterate_null`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueInterlacing

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (qzero qmul subst_qzero canonical qmul_canonical canonical_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms sum_delta_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiColumn (rowVanishes columnDerived)
open SourceCoefficientReductionSemiEuler (eulerCoefficient euler_coefficient_congr digit_congr)
open SourceCoefficientReductionUniqueCommutatorSum (support_free_at)
open SourceCoefficientReductionUniqueDescent
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueIterate
open SourceCoefficientReductionUniqueLoweredWeight (leveled)
open SourceCoefficientReductionUniqueLowering
open SourceCoefficientReductionUniqueMoveCells (shiftOf label_ne lowering_term_digit_zero)
open SourceCoefficientReductionUniqueRowCode

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deltaBody" => GaussianRationalMatrixFiniteSums.deltaBody

/-! ## Sums with one term -/

/-- The terms of `f` at the indices `i < q` other than `u` are zero. -/
def othersZero (f : PTm 2) (q u x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ neg (var 0 ≐ Syn.shift u) ⟶ inst2 f (var 0) (Syn.shift x) ≐ qzero)

ipra_subst othersZero [subst_up_shift', subst_lt, subst_neg, subst_inst2, subst_qzero]

theorem others_zero_at (f : PTm 2) (q u x i : PTm n) (h : Γ ⊢[PRAAx] othersZero f q u x) (hi : Γ ⊢[PRAAx] lt i q)
    (hne : Γ ⊢[PRAAx] neg (i ≐ u)) : Γ ⊢[PRAAx] inst2 f i x ≐ qzero := by
  ipra_elim h at i with [hi, hne] using [othersZero, subst_neg, subst_inst2, subst_qzero]

private theorem one_left (V : PTm n) (hV : Γ ⊢[PRAAx] canonical V) : Γ ⊢[PRAAx] qmul qone V ≐ V :=
  (GaussianRationalFiniteProduct.raw_one_left V).eqTrans (GaussianTranslatedNonconstant.recode_eq V hV)

private theorem inst_congr (f : PTm 2) (x : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] inst2 f i x ≐ inst2 f j x := congrInst2 f h (.eqRefl x)

private theorem single_term (f : PTm 2) (q u x i : PTm n) (h : Γ ⊢[PRAAx] othersZero f q u x)
    (hi : Γ ⊢[PRAAx] lt i q) (canon : Γ ⊢[PRAAx] canonical (inst2 f u x)) :
    Γ ⊢[PRAAx] inst2 f i x ≐ inst2 (deltaBody f) i (pairT u x) := by
  refine Prf.eqTrans ?_ (GaussianRationalMatrixFiniteSums.delta_body_at f u i x).eqSymm
  refine .orE (eq_or_ne i u) ?_ ?_
  · have same : (i ≐ u) :: Γ ⊢[PRAAx] i ≐ u := Prf.hyp0
    have canon' : (i ≐ u) :: Γ ⊢[PRAAx] canonical (inst2 f i x) := canonical_congr (inst_congr f x same) canon.wk
    exact ((qmul_congr (delta_equal u i same.eqSymm) (.eqRefl _)).eqTrans (one_left _ canon')).eqSymm
  · have other : neg (i ≐ u) :: Γ ⊢[PRAAx] neg (i ≐ u) := Prf.hyp0
    exact (others_zero_at f q u x i h.wk hi.wk other).eqTrans
      ((qmul_congr (delta_unequal u i (Order.ne_symm other)) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

/-- A finite sum whose terms other than the term `u` are zero is the term `u`. -/
theorem sum_single (f : PTm 2) (q u x : PTm n) (hu : Γ ⊢[PRAAx] lt u q) (h : Γ ⊢[PRAAx] othersZero f q u x)
    (canon : Γ ⊢[PRAAx] canonical (inst2 f u x)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum f q x ≐ inst2 f u x := by
  have terms : Γ ⊢[PRAAx] termsEqual f (deltaBody f) q x (pairT u x) := by
    unfold termsEqual
    ipra_enter [hi] with [h, canon] using [subst_othersZero, GaussianRationalHorner.subst_canonical, subst_inst2,
      subst_pairT]
    exact single_term f _ _ _ (var 0) h hi canon
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans (sum_delta_canonical f q u x hu canon)

/-! ## Nonzero terms of the lowering sum -/

/-- A nonzero summand of the lowering sum: the row has the colour `τ`, the move down is legitimate at `d`
and the coefficient that the summand reads is not zero. -/
theorem lowering_term_moves (Y N b Rc τ k d a : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (live : Γ ⊢[PRAAx] neg (loweringTerm Y N b Rc τ k d a ≐ qzero)) :
    Γ ⊢[PRAAx] (entry Rc a ≐ τ) ⋏ (lt zero (dg b (pairT a (succ k)) d) ⋏ (lt (succ (dg b (pairT a k) d)) b ⋏
      neg (exponentCoefficient Y N (monus d (shiftOf b k a)) ≐ qzero))) := by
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
  exact .andI hc (.andI hβ (.andI hα
    (.impI (.impE live.wk (lowering_term_null Y N b Rc τ k d a Prf.hyp0)))))

section Move

variable (b L u k d a : PTm n)

private theorem back_lo (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d))
    (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b) :
    Γ ⊢[PRAAx] lt zero (dg b (pairT a k) (monus d (shiftOf b k a))) :=
  lt_congr (.eqRefl _) (minus_move_lo b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hβ hα).eqSymm
    (Order.lt_succ_of_le (zero_le _))

private theorem back_hi (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d))
    (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b) :
    Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) (monus d (shiftOf b k a)))) b :=
  lt_congr (minus_move_hi b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hβ hα).eqSymm (.eqRefl b)
    (digit_lt b (pairT a (succ k)) d hb)

/-- A legitimate move down in the row `u` lowers its code by `b ^ (k + 1) - b ^ k`. -/
theorem row_code_lowered (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT u (succ k)) d)) (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT u k) d)) b) :
    Γ ⊢[PRAAx] rowCode b L u d + pw b k ≐ rowCode b L u (monus d (shiftOf b k u)) + pw b (succ k) :=
  (congrAdd (row_code_congr b L u (minus_plus b (pairT u k) (pairT u (succ k)) d hb hβ).eqSymm) (.eqRefl _)).eqTrans
    (row_code_raised b L u k _ hb hk (back_lo b k d u hb hβ hα) (back_hi b k d u hb hβ hα))

/-- A legitimate move down in another row leaves the code of the row `u`. -/
theorem row_code_lowered_other (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hβ : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d)) (hα : Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) d)) b)
    (hne : Γ ⊢[PRAAx] neg (u ≐ a)) :
    Γ ⊢[PRAAx] rowCode b L u d ≐ rowCode b L u (monus d (shiftOf b k a)) :=
  (row_code_congr b L u (minus_plus b (pairT a k) (pairT a (succ k)) d hb hβ).eqSymm).eqTrans
    (row_code_other b L u a k _ hb (back_lo b k d a hb hβ hα) (back_hi b k d a hb hβ hα) hne)

end Move

theorem power_step (b k : PTm n) (hb : Γ ⊢[PRAAx] le two b) : Γ ⊢[PRAAx] lt (pw b k) (pw b (succ k)) := by
  have one_le : Γ ⊢[PRAAx] le one (pw b k) := Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hb) k)
  have double := mul_le_mul_left (pw b k) hb
  refine le_trans ?_ (le_congr (.eqRefl _) (pw_succ b k).eqSymm double)
  exact le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) (add_le_add_left (pw b k) one_le)

/-! ## The bound on the code of the row in the iterates -/

/-- Every degree `d` with a nonzero coefficient of `Y` has `rowCode u d + p ≤ r`. -/
def rowBounded (Y N b L u p r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    neg (exponentCoefficient (Syn.shift Y) (Syn.shift N) (var 0) ≐ qzero) ⟶
    le (rowCode (Syn.shift b) (Syn.shift L) (Syn.shift u) (var 0) + Syn.shift p) (Syn.shift r))

ipra_subst rowBounded [subst_up_shift', subst_lt, subst_le, subst_neg, subst_exponentCoefficient, subst_qzero,
  subst_rowCode, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

theorem row_bounded_at (Y N b L u p r d : PTm n) (h : Γ ⊢[PRAAx] rowBounded Y N b L u p r)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient Y N d ≐ qzero)) : Γ ⊢[PRAAx] le (rowCode b L u d + p) r := by
  have hd : Γ ⊢[PRAAx] lt d (succ N) :=
    .orE (lt_or_le N d) (.botE _ (.impE hx.wk (exponent_outside Y N d Prf.hyp0)))
      (Order.lt_succ_of_le Prf.hyp0)
  ipra_elim h at d with [hd, hx] using [rowBounded, subst_le, subst_neg, subst_exponentCoefficient, subst_qzero,
    subst_rowCode, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

section Bound

variable (X H s b Rc τ k q L u R : PTm n)

/-- The bound of the iterate `m`: `rowCode u d + m · b ^ k ≤ R + m · b ^ (k + 1)`. -/
def iterateBounded (m : PTm n) : Fm PTm n :=
  rowBounded (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b L u (m * pw b k) (R + m * pw b (succ k))

ipra_subst iterateBounded [subst_rowBounded, subst_iterate, subst_iterateHorizon, PTm.subst_add, PTm.subst_mul, pw,
  subst_ap2, ConciseIPRA.PTm.subst_succ]

private def boundedSyntax (Y N b' L' u' p r : PTm n) : BFm n :=
  .all (succ N) (.imp (.not (.eq (exponentCoefficient (Syn.shift Y) (Syn.shift N) (var 0)) qzero))
    (.le (rowCode (Syn.shift b') (Syn.shift L') (Syn.shift u') (var 0) + Syn.shift p) (Syn.shift r)))

private theorem bounded_formula (Y N b' L' u' p r : PTm n) :
    formula (boundedSyntax Y N b' L' u' p r) = rowBounded Y N b' L' u' p r := rfl

private theorem bounded_term (m d a : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (ih : Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u R m)
    (above : Γ ⊢[PRAAx] lt (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k)) :
    Γ ⊢[PRAAx] loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k d a ≐ qzero := by
  refine .orE (eq_or_ne (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k d a) qzero)
    Prf.hyp0 ?_
  have hb1 : neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k d a ≐ qzero) :: Γ
      ⊢[PRAAx] b ≐ succ (pred b) := (Common.pos_of_two_le hb).wk
  have moves := lowering_term_moves _ _ b Rc τ k d a hb1 Prf.hyp0
  have bound := row_bounded_at _ _ b L u _ _ _ ih.wk moves.andE₂.andE₂.andE₂
  refine .botE _ (.orE (eq_or_ne u a) ?_ ?_)
  · have same : (u ≐ a) :: neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k d a ≐
        qzero) :: Γ ⊢[PRAAx] u ≐ a := Prf.hyp0
    have label (j : PTm n) := congrPairT same.eqSymm (Prf.eqRefl (Ax := PRAAx) j)
    have digits (j : PTm n) : (u ≐ a) :: neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc
        τ k d a ≐ qzero) :: Γ ⊢[PRAAx] dg b (pairT a j) d ≐ dg b (pairT u j) d :=
      congrAp2 remF (congrAp2 quoF (.eqRefl d) (congrAp2 powF (label j) (.eqRefl b))) (.eqRefl b)
    have shiftEq : (u ≐ a) :: neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k d a ≐
        qzero) :: Γ ⊢[PRAAx] shiftOf b k a ≐ shiftOf b k u :=
      congrMonus (congrAp2 powF (label _) (.eqRefl b)) (congrAp2 powF (label _) (.eqRefl b))
    have lowered := row_code_lowered b L u k d hb1.wk hk.wk.wk
      (lt_congr (.eqRefl _) (digits _) moves.andE₂.andE₁.wk)
      (lt_congr (congrSucc (digits _)) (.eqRefl _) moves.andE₂.andE₂.andE₁.wk)
    have bound' := le_congr (congrAdd (row_code_congr b L u (congrMonus (.eqRefl d) shiftEq)) (.eqRefl _)) (.eqRefl _)
      bound.wk
    refine lt_irrefl (R + succ m * pw b (succ k)) _ (lt_of_lt_of_le above.wk.wk ?_)
    ipra_le! with [lowered, bound']
  · have lowered := row_code_lowered_other b L u k d a hb1.wk moves.andE₂.andE₁.wk moves.andE₂.andE₂.andE₁.wk
      Prf.hyp0
    have step := le_of_lt (power_step b k hb).wk.wk
      (Γ := neg (u ≐ a) :: neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k d a ≐
        qzero) :: Γ)
    refine lt_irrefl (R + succ m * pw b (succ k)) _ (lt_of_lt_of_le above.wk.wk ?_)
    ipra_le! with [lowered, bound.wk, step]

private theorem bounded_step_at (m d : PTm n) (hb : Γ ⊢[PRAAx] le two b) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (hk : Γ ⊢[PRAAx] lt (succ k) L) (ih : Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u R m)
    (hx : Γ ⊢[PRAAx] neg (iterateCoefficient X H s b Rc τ k q (succ m) d ≐ qzero)) :
    Γ ⊢[PRAAx] le (rowCode b L u d + succ m * pw b k) (R + succ m * pw b (succ k)) := by
  refine .orE (lt_or_le (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k)) ?_ Prf.hyp0
  have above : lt (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k) :: Γ ⊢[PRAAx]
      lt (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k) := Prf.hyp0
  refine .botE _ (.impE hx.wk ((iterate_coefficient_succ X H s b Rc τ k q m d shifts).wk.eqTrans
    (sum_zero_of_terms loweringBody q _ ?_)))
  have hb' := hb.wk (ψ := lt (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k))
  have hk' := hk.wk (ψ := lt (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k))
  have ih' := ih.wk (ψ := lt (R + succ m * pw b (succ k)) (rowCode b L u d + succ m * pw b k))
  unfold zeroTerms
  ipra_enter [ha] with [hb', hk', ih', above] using [subst_iterateBounded, subst_loweringData, subst_iterate,
    subst_iterateHorizon, subst_rowCode, subst_lt, subst_le, PTm.subst_add, PTm.subst_mul, pw, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
  exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
    (bounded_term _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hb' hk' ih' above)

private theorem bounded_step (m : PTm n) (hb : Γ ⊢[PRAAx] le two b) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (hk : Γ ⊢[PRAAx] lt (succ k) L) (ih : Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u R m) :
    Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u R (succ m) := by
  unfold iterateBounded rowBounded
  ipra_enter [hd, hx] with [hb, shifts, hk, ih] using [subst_iterateBounded, subst_shiftsBounded, subst_iterate,
    subst_iterateHorizon, subst_rowCode, subst_lt, subst_le, subst_neg, subst_exponentCoefficient, subst_qzero,
    PTm.subst_add, PTm.subst_mul, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
  exact bounded_step_at _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts hk ih hx

private theorem bounded_zero (top : Γ ⊢[PRAAx] rowBounded X H b L u zero R) :
    Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u R zero := by
  have hN : Γ ⊢[PRAAx] H ≐ iterateHorizon H s zero := by unfold iterateHorizon; ipra_ring
  unfold iterateBounded
  ipra_eqSubsts (rowBounded (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Fm PTm 7)
    with [(iterate_zero X H s b Rc τ k q).eqSymm, hN, .eqRefl b, .eqRefl L, .eqRefl u,
      (zero_mul (pw b k)).eqSymm,
      ((congrAdd (.eqRefl R) (zero_mul (pw b (succ k)))).eqTrans (add_zero R)).eqSymm]
    from top using [subst_rowBounded]

/-- If the codes of the row `u` at the degrees with a nonzero coefficient of `X` are at most `R`, those of
the iterate `m` satisfy `rowCode u d + m · b ^ k ≤ R + m · b ^ (k + 1)`. -/
theorem iterate_row_bounded (m : PTm n) (hb : Γ ⊢[PRAAx] le two b) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (hk : Γ ⊢[PRAAx] lt (succ k) L) (top : Γ ⊢[PRAAx] rowBounded X H b L u zero R) :
    Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u R m := by
  let P : Fm PTm (n + 1) := iterateBounded (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc)
    (Syn.shift τ) (Syn.shift k) (Syn.shift q) (Syn.shift L) (Syn.shift u) (Syn.shift R) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_iterateBounded, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      bounded_zero X H s b Rc τ k q L u R top
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_iterateBounded, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hb, shifts, hk] using [subst_shiftsBounded, subst_lt, subst_le,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
    exact bounded_step _ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts hk ih
  have all : Γ ⊢[PRAAx] .all P := induction_of_formula _ (bounded_formula _ _ _ _ _ _ _) h0 (step1_of_all step)
  simpa only [P, subst_iterateBounded, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

end Bound

/-! ## The coefficient at the top degree -/

section Top

variable (X H s b Rc τ k q L u e lam mu : PTm n)

/-- The degree `e + m · δ_u`. -/
def topDegree (m : PTm n) : PTm n := e + m * shiftOf b k u

ipra_subst topDegree [PTm.subst_add, PTm.subst_mul, subst_moveShift, subst_pairT, ConciseIPRA.PTm.subst_succ]

/-- For `m ≤ dg b (pairT u k) e`: the coefficient of the iterate `m` at `e + m · δ_u` is not zero, the digit
of that degree at `pairT u k` is `dg b (pairT u k) e - m`, and its code of the row `u` is
`rowCode u e + m · (b ^ (k + 1) - b ^ k)`. -/
def topLaw (m : PTm n) : Fm PTm n :=
  le m (dg b (pairT u k) e) ⟶
    (neg (iterateCoefficient X H s b Rc τ k q m (topDegree b k u e m) ≐ qzero) ⋏
      ((dg b (pairT u k) (topDegree b k u e m) + m ≐ dg b (pairT u k) e) ⋏
        (rowCode b L u (topDegree b k u e m) + m * pw b k ≐ rowCode b L u e + m * pw b (succ k))))

ipra_subst topLaw [subst_le, subst_neg, subst_iterateCoefficient, subst_topDegree, subst_qzero, subst_rowCode,
  PTm.subst_add, PTm.subst_mul, dg, pw, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]

private def topSyntax (m : PTm n) : BFm n :=
  .imp (.le m (dg b (pairT u k) e))
    (.and (.not (.eq (iterateCoefficient X H s b Rc τ k q m (topDegree b k u e m)) qzero))
      (.and (.eq (dg b (pairT u k) (topDegree b k u e m) + m) (dg b (pairT u k) e))
        (.eq (rowCode b L u (topDegree b k u e m) + m * pw b k) (rowCode b L u e + m * pw b (succ k)))))

private theorem top_formula (m : PTm n) :
    formula (topSyntax X H s b Rc τ k q L u e m) = topLaw X H s b Rc τ k q L u e m := rfl

private theorem top_zero (live : Γ ⊢[PRAAx] neg (exponentCoefficient X H e ≐ qzero)) :
    Γ ⊢[PRAAx] topLaw X H s b Rc τ k q L u e zero := by
  have degree : Γ ⊢[PRAAx] topDegree b k u e zero ≐ e := by unfold topDegree; ipra_ring
  have coefficient : Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q zero (topDegree b k u e zero) ≐
      exponentCoefficient X H e :=
    (iterate_coefficient_zero X H s b Rc τ k q _).eqTrans (by
      ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl X, .eqRefl H, degree]
        using [subst_exponentCoefficient])
  refine .impI (Prf.wk (.andI (.impI (.impE live.wk (coefficient.wk.eqSymm.eqTrans Prf.hyp0))) (.andI ?_ ?_)))
  · exact (add_zero _).eqTrans (digit_congr b _ degree)
  · exact (congrAdd (row_code_congr b L u degree) (zero_mul _)).eqTrans
      (congrAdd (.eqRefl _) (zero_mul (pw b (succ k))).eqSymm)

/-- In the lowering sum of the iterate `m` at a degree `z` above the bound only the row `u` contributes. -/
private theorem other_rows (m z a : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (bound : Γ ⊢[PRAAx] iterateBounded X H s b Rc τ k q L u (rowCode b L u e) m)
    (code : Γ ⊢[PRAAx] rowCode b L u z + succ m * pw b k ≐ rowCode b L u e + succ m * pw b (succ k))
    (hne : Γ ⊢[PRAAx] neg (a ≐ u)) :
    Γ ⊢[PRAAx] loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k z a ≐ qzero := by
  refine .orE (eq_or_ne (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k z a) qzero)
    Prf.hyp0 ?_
  have moves := lowering_term_moves _ _ b Rc τ k z a (Common.pos_of_two_le hb).wk
    (Prf.hyp0 : neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k z a ≐ qzero) :: Γ
      ⊢[PRAAx] _)
  have low := row_bounded_at _ _ b L u _ _ _ bound.wk moves.andE₂.andE₂.andE₂
  have lowered := row_code_lowered_other b L u k z a (Common.pos_of_two_le hb).wk moves.andE₂.andE₁
    moves.andE₂.andE₂.andE₁ (Order.ne_symm hne).wk
  have code' := code.wk
    (ψ := neg (loweringTerm (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k z a ≐ qzero))
  refine lt_irrefl (pw b k) _ (lt_of_lt_of_le (power_step b k hb).wk ?_)
  ipra_le! with [low, lowered, code']

private theorem top_succ (m : PTm n) (hb : Γ ⊢[PRAAx] le two b) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b) (canon : Γ ⊢[PRAAx] canonicalRow X H)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (hu : Γ ⊢[PRAAx] lt u q) (hc : Γ ⊢[PRAAx] entry Rc u ≐ τ)
    (top : Γ ⊢[PRAAx] rowBounded X H b L u zero (rowCode b L u e))
    (hm : Γ ⊢[PRAAx] lt m (dg b (pairT u k) e))
    (coef : Γ ⊢[PRAAx] neg (iterateCoefficient X H s b Rc τ k q m (topDegree b k u e m) ≐ qzero))
    (digit : Γ ⊢[PRAAx] dg b (pairT u k) (topDegree b k u e m) + m ≐ dg b (pairT u k) e)
    (code : Γ ⊢[PRAAx] rowCode b L u (topDegree b k u e m) + m * pw b k ≐
      rowCode b L u e + m * pw b (succ k)) :
    Γ ⊢[PRAAx] neg (iterateCoefficient X H s b Rc τ k q (succ m) (topDegree b k u e (succ m)) ≐ qzero) ⋏
      ((dg b (pairT u k) (topDegree b k u e (succ m)) + succ m ≐ dg b (pairT u k) e) ⋏
        (rowCode b L u (topDegree b k u e (succ m)) + succ m * pw b k ≐
          rowCode b L u e + succ m * pw b (succ k))) := by
  let z := topDegree b k u e m
  have hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_two_le hb
  have next : Γ ⊢[PRAAx] topDegree b k u e (succ m) ≐ z + shiftOf b k u := by
    show Γ ⊢[PRAAx] e + succ m * shiftOf b k u ≐ e + m * shiftOf b k u + shiftOf b k u
    ipra_ring
  have hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT u k) z) := by
    ipra_le! with [digit, hm]
  have free := support_free_at _ _ b Rc τ k q z u
    (leveled_free _ _ _ _ _ _ _ _ _ _ (iterate_leveled X H s b Rc τ k q lam mu m hb1 level) room) hu hc coef
  have hhi := free.andE₂
  have digit' := plus_move_lo b (pairT u k) (pairT u (succ k)) z hb1 (label_lt u k) hlo
  have code' := row_code_raised b L u k z hb1 hk hlo hhi
  have codeNext : Γ ⊢[PRAAx] rowCode b L u (z + shiftOf b k u) + succ m * pw b k ≐
      rowCode b L u e + succ m * pw b (succ k) := by
    ipra_lc natEq code + natEq code'
  have present : Γ ⊢[PRAAx] lt zero (dg b (pairT u (succ k)) (z + shiftOf b k u)) :=
    lt_congr (.eqRefl _) (plus_move_hi b (pairT u k) (pairT u (succ k)) z hb1 (label_lt u k) hlo hhi).eqSymm
      (Order.lt_succ_of_le (zero_le _))
  have others : Γ ⊢[PRAAx] othersZero loweringBody q u
      (loweringData (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k (z + shiftOf b k u)) := by
    have bound := iterate_row_bounded X H s b Rc τ k q L u (rowCode b L u e) m hb shifts hk top
    unfold othersZero
    ipra_enter [ha, hne] with [hb, bound, codeNext] using [subst_iterateBounded, subst_loweringData, subst_iterate,
      subst_iterateHorizon, subst_rowCode, subst_le, subst_neg, subst_moveShift, PTm.subst_add, PTm.subst_mul, pw,
      subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
    exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
      (other_rows _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hb bound codeNext hne)
  have read := lowering_body_at (Γ := Γ) (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k
    (z + shiftOf b k u) u
  have single : Γ ⊢[PRAAx] loweringSum (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k q
        (z + shiftOf b k u) ≐
      multiple (dg b (pairT u k) z) (iterateCoefficient X H s b Rc τ k q m z) :=
    (sum_single loweringBody q u _ hu others (canonical_congr read (qmul_canonical _ _))).eqTrans
      (read.eqTrans ((lowering_term_live _ _ b Rc τ k (z + shiftOf b k u) u hc present).eqTrans
        (euler_coefficient_congr _ _ b (pairT u k) (plus_minus b (pairT u k) (pairT u (succ k)) z))))
  have whole : Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q (succ m) (topDegree b k u e (succ m)) ≐
      multiple (dg b (pairT u k) z) (iterateCoefficient X H s b Rc τ k q m z) :=
    (iterate_coefficient_succ X H s b Rc τ k q m _ shifts).eqTrans
      ((lowering_sum_congr _ _ b Rc τ k q next).eqTrans single)
  refine .andI (.impI (.impE coef.wk (multiple_zero _ _ hlo.wk
      (iterate_canonical X H s b Rc τ k q m z shifts canon).wk (whole.wk.eqSymm.eqTrans Prf.hyp0)))) (.andI ?_ ?_)
  · have moved := digit_congr (Γ := Γ) b (pairT u k) next
    have digit₀ : Γ ⊢[PRAAx] dg b (pairT u k) z + m ≐ dg b (pairT u k) e := digit
    ipra_lc natEq moved + natEq digit' + natEq digit₀
  · exact (congrAdd (row_code_congr b L u next) (.eqRefl _)).eqTrans codeNext

private theorem top_step (m : PTm n) (hb : Γ ⊢[PRAAx] le two b) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b) (canon : Γ ⊢[PRAAx] canonicalRow X H)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (hu : Γ ⊢[PRAAx] lt u q) (hc : Γ ⊢[PRAAx] entry Rc u ≐ τ)
    (top : Γ ⊢[PRAAx] rowBounded X H b L u zero (rowCode b L u e))
    (ih : Γ ⊢[PRAAx] topLaw X H s b Rc τ k q L u e m) : Γ ⊢[PRAAx] topLaw X H s b Rc τ k q L u e (succ m) := by
  refine .impI ?_
  have hm : le (succ m) (dg b (pairT u k) e) :: Γ ⊢[PRAAx] lt m (dg b (pairT u k) e) := Prf.hyp0
  have prev := Prf.impE ih.wk (le_of_lt hm)
  exact top_succ X H s b Rc τ k q L u e lam mu m hb.wk shifts.wk room.wk canon.wk level.wk hk.wk hu.wk hc.wk top.wk
    hm prev.andE₁ prev.andE₂.andE₁ prev.andE₂.andE₂

/-- The law `topLaw` for every `m`. -/
theorem top_coefficient (m : PTm n) (hb : Γ ⊢[PRAAx] le two b) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b) (canon : Γ ⊢[PRAAx] canonicalRow X H)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (hu : Γ ⊢[PRAAx] lt u q) (hc : Γ ⊢[PRAAx] entry Rc u ≐ τ)
    (top : Γ ⊢[PRAAx] rowBounded X H b L u zero (rowCode b L u e))
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient X H e ≐ qzero)) :
    Γ ⊢[PRAAx] topLaw X H s b Rc τ k q L u e m := by
  let P : Fm PTm (n + 1) := topLaw (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc)
    (Syn.shift τ) (Syn.shift k) (Syn.shift q) (Syn.shift L) (Syn.shift u) (Syn.shift e) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_topLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      top_zero X H s b Rc τ k q L u e live
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_topLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hb, shifts, room, canon, level, hk, hu, hc, top] using [subst_shiftsBounded, subst_lt,
      subst_le, subst_canonicalRow, SourceCoefficientReductionUniqueLoweredWeight.subst_leveled, subst_entry,
      subst_rowBounded, subst_rowCode, PTm.subst_add, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two,
      one]
    exact top_step _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts room canon level hk hu hc top ih
  have all : Γ ⊢[PRAAx] .all P :=
    induction_of_formula _ (top_formula _ _ _ _ _ _ _ _ _ _ _ _) h0 (step1_of_all step)
  simpa only [P, subst_topLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

end Top

/-! ## The bound -/

/-- The power of the largest label bounds all shifts. -/
theorem shifts_bounded_power (b k q : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] shiftsBounded (pw b (pairT q (succ k))) b k q := by
  unfold shiftsBounded
  ipra_enter [ha] with [hb] using [pw, subst_ap2, subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
  exact le_trans (Common.monus_le_self _ _)
    (pw_le_pw_exp (Common.one_le_of_pos hb) (pairT_mono (le_of_lt ha) (le_refl _)))

/-- The interlacing bound. Let `X` be a buffer with canonical coefficients of the weights `λ`, `μ` in the
columns `k`, `k + 1` (rows below `q` of the colour `τ`) that is killed by the raising derivation, with
`λ + μ + 1 < b`. Let `u < q` be a row of the colour `τ` and `e` a degree with a nonzero coefficient whose code
of the row `u` is the largest. Then the digit of `e` at `pairT u k` is at most `λ - μ`. -/
theorem interlacing_bound (X H b Rc τ k q L u e lam mu : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b) (canon : Γ ⊢[PRAAx] canonicalRow X H)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (hu : Γ ⊢[PRAAx] lt u q) (hc : Γ ⊢[PRAAx] entry Rc u ≐ τ)
    (top : Γ ⊢[PRAAx] rowBounded X H b L u zero (rowCode b L u e))
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient X H e ≐ qzero)) :
    Γ ⊢[PRAAx] le (dg b (pairT u k) e + mu) lam := by
  have hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_two_le hb
  have shifts := shifts_bounded_power b k q hb1
  have law := Prf.impE (top_coefficient X H _ b Rc τ k q L u e lam mu (dg b (pairT u k) e) hb shifts room canon level
    hk hu hc top live) (le_refl _)
  refine .orE (lt_or_le lam (dg b (pairT u k) e + mu)) ?_ Prf.hyp0
  exact .botE _ (.impE law.andE₁.wk (iterate_null X H _ b Rc τ k q lam mu (dg b (pairT u k) e) _ hb1.wk shifts.wk
    room.wk canon.wk level.wk killed.wk (lt_congr (.eqRefl _) (add_comm _ _) Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueInterlacing
