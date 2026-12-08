import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueIterate
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianRationalCoefficientRecursion

/-!
# The iterates of the lowering operator vanish above the difference of the weights

Notation as in `SourceCoefficientReductionUniqueIterate`: `X` is a buffer of horizon `H` with
canonical coefficients, of the weights `λ` and `μ` in the columns `k` and `k + 1` (over the rows below
`q` of the colour `τ`), killed by the column-raising derivation `E`, with `λ + μ + 1 < b`.

Proved, for arbitrary terms in an arbitrary context:

* `multiple_cancel`: `p · V = p' · V` with `p' < p` and `V` canonical gives `V = 0`;
* `iterate_canonical`: the coefficients of every iterate are canonical;
* `iterate_null`: if `λ < μ + m`, every coefficient of `F^m X` is zero. With `m = λ - μ + 1` this is
  `F^{λ - μ + 1} X = 0`; for `λ < μ` it says `X = 0`.

The proof of `iterate_null` descends from `m > λ`, where the weight of the column `k` would be
negative (`SourceCoefficientReductionUniqueLoweredWeight.leveled_null`): if `F^{m+1} X = 0` and
`λ < μ + m`, then `iterate_identity` gives
`((m+1)² + (m+1) μ) · F^m X = ((m+1)(λ+1)) · F^m X` with two different scalars.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDescent

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul subst_qzero canonical qmul_canonical canonical_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qone qzero_canonical qadd_congr qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale
  (naturalPoint subst_naturalPoint natural_point_zero natural_point_one natural_point_add natScale_as_product)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (distribute_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open SourceCoefficientReductionSemiColumn
  (rowVanishes subst_rowVanishes vanishes_at columnDerived columnData subst_columnData colourBody labelBody)
open SourceCoefficientReductionSemiDerivation
  (raisingSum raisingData subst_raisingData raisingBody raising_body_at derived_row_coefficient)
open SourceCoefficientReductionSignedScalar
  (signed subst_signed signed_congr signed_congr_parts signed_zero signed_one signed_add signed_of_equal)
open SourceCoefficientReductionUniqueCommutator (subst_columnDerived)
open SourceCoefficientReductionUniqueIterate
open SourceCoefficientReductionUniqueLoweredWeight (leveled subst_leveled leveled_null)
open SourceCoefficientReductionUniqueLowering (loweringBody loweringSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

/-! ## Cancellation of a natural scalar -/

private theorem natural_congr {p p' : PTm n} (h : Γ ⊢[PRAAx] p ≐ p') :
    Γ ⊢[PRAAx] naturalPoint p ≐ naturalPoint p' := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

/-- The code of a natural number is the natural point of the Gaussian rationals. -/
theorem signed_natural (p : PTm n) : Γ ⊢[PRAAx] signed p zero ≐ naturalPoint p := by
  ipra_qfind_at p with (signed (var 0) zero ≐ naturalPoint (var 0)) [subst_signed, subst_naturalPoint]
  · exact signed_zero.eqTrans natural_point_zero.eqSymm
  · ipra_step [ih]
    have up : Γ.map Fm.shift ⊢[PRAAx] naturalPoint (one : PTm (n + 1)) ≐ qone := natural_point_one
    have split : (signed (var 0) zero ≐ naturalPoint (var 0)) :: Γ.map Fm.shift ⊢[PRAAx]
        signed (succ (var 0)) zero ≐ qadd (signed (var 0) zero) (signed one zero) :=
      ((signed_add (var 0) zero one zero).eqTrans (signed_congr (by ipra_ring))).eqSymm
    exact split.eqTrans ((qadd_congr ih (signed_one.eqTrans up.wk.eqSymm)).eqTrans
      ((natural_point_add _ _).eqTrans (natural_congr (succ_eq_add_one _).eqSymm)))

/-- A positive multiple of a canonical code is zero only for the zero code. -/
theorem multiple_zero (p V : PTm n) (hp : Γ ⊢[PRAAx] lt zero p) (hV : Γ ⊢[PRAAx] canonical V)
    (h : Γ ⊢[PRAAx] multiple p V ≐ qzero) : Γ ⊢[PRAAx] V ≐ qzero := by
  have scaled (W : PTm n) : Γ ⊢[PRAAx] GaussianRationalNaturalScale.natScale p W ≐ multiple p W :=
    (natScale_as_product p W).eqTrans (qmul_congr (signed_natural p).eqSymm (.eqRefl W))
  exact GaussianRationalCoefficientRecursion.scale_cancel p V qzero hp hV qzero_canonical
    ((scaled V).eqTrans (h.eqTrans ((scaled qzero).eqTrans (multiple_null (.eqRefl _))).eqSymm))

/-- Two different natural multiples of a canonical code are equal only for the zero code. -/
theorem multiple_cancel (p p' V : PTm n) (hp : Γ ⊢[PRAAx] lt p' p) (hV : Γ ⊢[PRAAx] canonical V)
    (h : Γ ⊢[PRAAx] multiple p V ≐ multiple p' V) : Γ ⊢[PRAAx] V ≐ qzero := by
  have gap := eq_add_of_le hp
  have both (t : PTm n) : Γ ⊢[PRAAx] qadd (multiple t V) (qmul (signed zero p') V) ≐ qmul (signed t p') V :=
    (distribute_right _ _ V).eqSymm.eqTrans
      (qmul_congr ((signed_add t zero zero p').eqTrans (signed_congr (by ipra_ring))) (.eqRefl V))
  have null : Γ ⊢[PRAAx] qmul (signed p p') V ≐ qzero :=
    (both p).eqSymm.eqTrans ((qadd_congr h (.eqRefl _)).eqTrans ((both p').eqTrans
      ((qmul_congr (signed_of_equal (.eqRefl p')) (.eqRefl V)).eqTrans (qmul_zero_left V))))
  refine multiple_zero (succ (monus p (succ p'))) V (Order.lt_succ_of_le (zero_le _)) hV ?_
  refine (qmul_congr (signed_congr ?_) (.eqRefl V)).eqTrans null
  ipra_lc -natEq gap

/-! ## Canonical coefficients -/

/-- Every coefficient of the buffer `X` up to the horizon `H` is a canonical code. -/
def canonicalRow (X H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶ canonical (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)))

ipra_subst canonicalRow [subst_up_shift', subst_lt, GaussianRationalHorner.subst_canonical,
  subst_exponentCoefficient, ConciseIPRA.PTm.subst_succ]

theorem canonical_row_at (X H e : PTm n) (h : Γ ⊢[PRAAx] canonicalRow X H) :
    Γ ⊢[PRAAx] canonical (exponentCoefficient X H e) := by
  refine .orE (lt_or_le H e) (canonical_congr (exponent_outside X H e Prf.hyp0) qzero_canonical) ?_
  have inside : le e H :: Γ ⊢[PRAAx] lt e (succ H) := Order.lt_succ_of_le Prf.hyp0
  have h' : le e H :: Γ ⊢[PRAAx] canonicalRow X H := h.wk
  ipra_elim h' at e with [inside] using [canonicalRow, GaussianRationalHorner.subst_canonical,
    subst_exponentCoefficient, ConciseIPRA.PTm.subst_succ]

section Null

variable (X H s b Rc τ k q lam mu : PTm n)

private theorem coefficient_index (e : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q m e ≐ iterateCoefficient X H s b Rc τ k q m' e := by
  ipra_congr (iterateCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) :
      PTm 10) with [.eqRefl X, .eqRefl H, .eqRefl s, .eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k, .eqRefl q, h,
        .eqRefl e] using [subst_iterateCoefficient]

/-- The coefficients of the iterates are canonical. -/
theorem iterate_canonical (m e : PTm n) (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) : Γ ⊢[PRAAx] canonical (iterateCoefficient X H s b Rc τ k q m e) := by
  refine .orE (zero_or_succ m) ?_ ?_
  · exact canonical_congr ((coefficient_index X H s b Rc τ k q e Prf.hyp0).eqTrans
      (iterate_coefficient_zero X H s b Rc τ k q e)) (canonical_row_at X H e canon.wk)
  · exact canonical_congr ((coefficient_index X H s b Rc τ k q e Prf.hyp0).eqTrans
      (iterate_coefficient_succ X H s b Rc τ k q (pred m) e shifts.wk))
      (GaussianRationalFiniteSum.sum_canonical loweringBody q _)

/-! ## The descent -/

/-- The derivation of a buffer without coefficients has no coefficients. -/
theorem derived_null (Z N e : PTm n) (h : Γ ⊢[PRAAx] rowVanishes Z N) :
    Γ ⊢[PRAAx] exponentCoefficient (columnDerived Z N b Rc τ k q) N e ≐ qzero := by
  refine (derived_row_coefficient colourBody labelBody shiftBody Z N b (columnData b Rc τ k) q e).eqTrans
    (sum_zero_of_terms _ _ _ ?_)
  unfold zeroTerms
  ipra_enter [ha] with [h] using [subst_raisingData, subst_rowVanishes, subst_columnData]
  exact (raising_body_at colourBody labelBody shiftBody _ _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (vanishes_at _ _ _ h)).eqTrans (qmul_zero_right _))).eqTrans
      (qmul_zero_right _))

/-- The iterate `m` has no coefficients. -/
def iterateNull (m : PTm n) : Fm PTm n :=
  rowVanishes (iterate X H s b Rc τ k q m) (iterateHorizon H s m)

ipra_subst iterateNull [subst_rowVanishes, subst_iterate, subst_iterateHorizon]

private theorem null_step_at (m d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) (hm : Γ ⊢[PRAAx] lt lam (mu + m))
    (next : Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q (succ m)) :
    Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q m d ≐ qzero := by
  have law := iterate_identity X H s b Rc τ k q lam mu m d hb shifts room level killed
  have equal : Γ ⊢[PRAAx] multiple (succ m * succ m + succ m * mu) (iterateCoefficient X H s b Rc τ k q m d) ≐
      multiple (succ m * succ lam) (iterateCoefficient X H s b Rc τ k q m d) :=
    (qzero_add _ (qmul_canonical _ _)).eqSymm.eqTrans
      ((qadd_congr (derived_null b Rc τ k q _ _ d next).eqSymm (.eqRefl _)).eqTrans law)
  refine multiple_cancel _ _ _ ?_ (iterate_canonical X H s b Rc τ k q m d shifts canon) equal
  have smaller : Γ ⊢[PRAAx] lt (succ lam) (succ m + mu) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.succ_le_succ hm)
  exact lt_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ m * (succ m + mu) ≐ succ m * succ m + succ m * mu)
    (Order.mul_lt_mul_left (Common.one_le_succ m) smaller)

private theorem null_step (m : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) (hm : Γ ⊢[PRAAx] lt lam (mu + m))
    (next : Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q (succ m)) : Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q m := by
  unfold iterateNull rowVanishes
  ipra_enter [hd] with [hb, shifts, room, canon, level, killed, hm, next] using [subst_shiftsBounded,
    subst_leveled, subst_canonicalRow, subst_lt, subst_rowVanishes, subst_columnDerived, subst_iterateNull,
    subst_iterate, subst_iterateHorizon, PTm.subst_add, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact null_step_at _ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts room canon level killed hm next

private theorem null_top (m : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu) (hm : Γ ⊢[PRAAx] lt lam m) :
    Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q m := by
  unfold iterateNull rowVanishes
  ipra_enter [hd] with [hb, level, hm] using [subst_leveled, subst_lt, subst_iterate, subst_iterateHorizon,
    PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact leveled_null _ _ _ _ _ _ _ _ _ _ (var 0) (iterate_leveled _ _ _ _ _ _ _ _ _ _ _ hb level) hm

/-- The iterates `m ≤ λ + 1` with `λ < m + j` and `λ < μ + m` have no coefficients. -/
def descentLaw (j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (succ (Syn.shift lam))) ⟶ (lt (Syn.shift lam) (var 0 + Syn.shift j) ⟶
    (lt (Syn.shift lam) (Syn.shift mu + var 0) ⟶
      iterateNull (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k)
        (Syn.shift q) (var 0))))

ipra_subst descentLaw [subst_up_shift', subst_lt, PTm.subst_add, subst_iterateNull, ConciseIPRA.PTm.subst_succ]

private def nullSyntax (Y N : PTm n) : BFm n :=
  .all (succ N) (.eq (exponentCoefficient (Syn.shift Y) (Syn.shift N) (var 0)) qzero)

private def descentSyntax (j : PTm n) : BFm n :=
  .all (succ (succ lam)) (.imp (.lt (Syn.shift lam) (var 0 + Syn.shift j))
    (.imp (.lt (Syn.shift lam) (Syn.shift mu + var 0))
      (nullSyntax (iterate (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc) (Syn.shift τ)
        (Syn.shift k) (Syn.shift q) (var 0)) (iterateHorizon (Syn.shift H) (Syn.shift s) (var 0)))))

private theorem descent_formula (j : PTm n) :
    formula (descentSyntax X H s b Rc τ k q lam mu j) = descentLaw X H s b Rc τ k q lam mu j := rfl

theorem descent_at (j m : PTm n) (h : Γ ⊢[PRAAx] descentLaw X H s b Rc τ k q lam mu j)
    (h1 : Γ ⊢[PRAAx] lt m (succ (succ lam))) (h2 : Γ ⊢[PRAAx] lt lam (m + j)) (h3 : Γ ⊢[PRAAx] lt lam (mu + m)) :
    Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q m := by
  ipra_elim h at m with [h1, h2, h3] using [descentLaw, subst_iterateNull]

private theorem descent_step_at (j m : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H)
    (ih : Γ ⊢[PRAAx] descentLaw X H s b Rc τ k q lam mu j)
    (h2 : Γ ⊢[PRAAx] lt lam (m + succ j)) (h3 : Γ ⊢[PRAAx] lt lam (mu + m)) :
    Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q m := by
  refine .orE (lt_or_le lam m) (null_top X H s b Rc τ k q lam mu m hb.wk level.wk Prf.hyp0) ?_
  have small : le m lam :: Γ ⊢[PRAAx] le m lam := Prf.hyp0
  refine null_step X H s b Rc τ k q lam mu m hb.wk shifts.wk room.wk canon.wk level.wk killed.wk h3.wk
    (descent_at X H s b Rc τ k q lam mu j (succ m) ih.wk
      (Common.succ_le_succ (Common.succ_le_succ small)) (lt_congr (.eqRefl _) (by ipra_ring) h2.wk)
      (lt_of_lt_of_le h3.wk (add_le_add_left mu (le_succ_self m))))

private theorem descent_step (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H)
    (ih : Γ ⊢[PRAAx] descentLaw X H s b Rc τ k q lam mu j) :
    Γ ⊢[PRAAx] descentLaw X H s b Rc τ k q lam mu (succ j) := by
  unfold descentLaw
  ipra_enter [h1, h2, h3] with [hb, shifts, room, canon, level, killed, ih] using [subst_shiftsBounded,
    subst_leveled, subst_canonicalRow, subst_rowVanishes, subst_columnDerived, subst_descentLaw,
    subst_iterateNull, subst_lt, PTm.subst_add, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact descent_step_at _ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts room canon level killed ih h2 h3

private theorem descent_all (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) :
    Γ ⊢[PRAAx] descentLaw X H s b Rc τ k q lam mu j := by
  let P : Fm PTm (n + 1) := descentLaw (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc)
    (Syn.shift τ) (Syn.shift k) (Syn.shift q) (Syn.shift lam) (Syn.shift mu) (var 0)
  have base : Γ ⊢[PRAAx] descentLaw X H s b Rc τ k q lam mu zero := by
    unfold descentLaw
    ipra_enter [h1, h2, h3] with [hb, level] using [subst_leveled, subst_iterateNull, subst_lt, PTm.subst_add,
      PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact null_top _ _ _ _ _ _ _ _ _ _ (var 0) hb level (lt_congr (.eqRefl _) (add_zero _) h2)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_descentLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_descentLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hb, shifts, room, canon, level, killed] using [subst_shiftsBounded, subst_leveled,
      subst_canonicalRow, subst_rowVanishes, subst_columnDerived, subst_lt, PTm.subst_add, PTm.subst_pred,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact descent_step _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts room canon level killed ih
  have all : Γ ⊢[PRAAx] .all P :=
    induction_of_formula _ (descent_formula _ _ _ _ _ _ _ _ _ _ _) h0 (step1_of_all step)
  simpa only [P, subst_descentLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE j

/-- For a buffer `X` with canonical coefficients of the weights `λ`, `μ` that is killed by the raising
derivation, with `λ + μ + 1 < b`: if `λ < μ + m`, every coefficient of `F^m X` is zero. -/
theorem iterate_null (m d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (canon : Γ ⊢[PRAAx] canonicalRow X H) (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) (hm : Γ ⊢[PRAAx] lt lam (mu + m)) :
    Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q m d ≐ qzero := by
  have null : Γ ⊢[PRAAx] iterateNull X H s b Rc τ k q m := by
    refine .orE (lt_or_le lam m) (null_top X H s b Rc τ k q lam mu m hb.wk level.wk Prf.hyp0) ?_
    have small : le m lam :: Γ ⊢[PRAAx] le m lam := Prf.hyp0
    exact descent_at X H s b Rc τ k q lam mu (succ lam) m
      (descent_all X H s b Rc τ k q lam mu (succ lam) hb shifts room canon level killed).wk
      (Order.lt_succ_of_le (le_trans small (le_succ_self lam))) (le_add_left (succ lam) m) hm.wk
  exact vanishes_at _ _ d null

end Null

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDescent
