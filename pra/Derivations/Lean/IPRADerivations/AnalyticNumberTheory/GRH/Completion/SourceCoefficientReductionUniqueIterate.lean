import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueCommutator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueLoweredWeight
import IPRADerivations.Core.OrderTactics

/-!
# The iterates of the column-lowering operator on a buffer killed by the raising derivation

## The form of the uniqueness proof

The statement to prove is
`SourceCoefficientReductionUniqueWeightReduction.sourceWeightedUniqueness`: a row `X` of the class of
the cell `(Q, c)` (supported on the filling monomials, killed by the raising derivations `E^τ_k`, of
the weight of the cell) that vanishes at the pivot degrees of the family is zero. The plan of
`SourceCoefficientReductionSemiPivotReduction` is an induction on the row count in which the pair
`(c, X)` is replaced by a child cell and the top layer of `X`. That induction quantifies over the
row, its support condition does not pass to the top layer, and the top layers are new buffers. None
of this is needed: the top layers for the rows `Q - 1, …, u + 1` are all determined by one degree of
the original row. The proof of the later modules is therefore the following, with `X` fixed.

* Order. For a degree `e` let `r_a(e) = Σ_{k < L} dg b (a, k) e · b ^ k` be the code of the digits of
  the row `a` (`L` is a bound of the heights) and `K(e) = Σ_{a < Q} r_a(e) · (b ^ L) ^ a`. The order of
  `K` compares the last row first, and in a row the highest column first. A move
  `x_{a,k} → x_{a,k+1}` raises `K` by more than the rows below `a` contribute to `K`.
* Induction. The formula is `T(j)`: every degree `e ≤ H` with `K(e) + j ≥ (b ^ L) ^ Q` has the
  coefficient zero in `X`. It is a bounded formula in `j` with the fixed parameters `X`, `S`, `Q`,
  `c`; the row and the cell are not replaced. The step from `j` to `j + 1` is the statement: a degree
  `e*` with a nonzero coefficient such that all degrees of larger `K` have the coefficient zero is the
  pivot degree of a member of the family of the cell `(Q, c)`.
* Interlacing bound at `e*`. For a row `u < Q` of the colour `τ` let `X_u` be the buffer of the
  coefficients of `X` at the degrees whose digits in the rows above `u` are those of `e*`. It is
  killed by the derivation `E^τ_k` over the rows up to `u` alone, because the summand of a row
  `a > u` reads `X` at a degree of larger `K`; it has the weights
  `λ_j = Σ_{a ≤ u, Rc[a] = τ} dg b (a, j) e*`; and the row `u` of its degrees is at most the row `u` of
  `e*` in the order of `r_u`. The operators of this module applied to `X_u` give
  `dg b (u, k) e* + λ_{k+1} ≤ λ_k`.
* Cells. The word `w_u` with the digits of the row `u` of `e*` is an interlacing word of the cell
  `c_{u+1}` by this bound, where `c_Q = c` and `c_u = childAddress (profile S u c_{u+1}) w_u`. The
  chain `c_u` is one primitive recursion in `e*` and `c`. A bounded downward induction shows that the
  weight of `c_u` is the weight of the rows below `u` of `e*`, and a bounded upward induction shows
  that the part of `e*` in the rows below `u` is the pivot degree of a member of the cell `(u, c_u)`.

So all inductions are over bounded formulas with fixed parameters. The class in this argument is:
(R) `raisedClass`, (W) the weight equations at the supported degrees, and the condition that a
supported degree is a monomial in the rows below `Q`; the support condition (S) for the tables is used
only to derive the last two. The conditions read the coefficients through `recode`; the buffers `X_u`
hold the recoded coefficients, so that all later identities are literal equations of codes.

## Proved in this module

Let `E` be the column-raising derivation and `F` the column-lowering operator of a colour `τ` and the
columns `k`, `k + 1` over the rows below `q`. For a buffer `X` of horizon `H` and a step `s` put
`N_n = iterateHorizon H s n = H + n · s`, `Y_0 = X` and `Y_{n+1} = loweredRow Y_n N_n N_{n+1} b Rc τ k q`
(`iterate X H s b Rc τ k q n`, one primitive recursion in `n`).

* `lowering_sum_relation`: if `A[x] + α · B[x] = β · B[x]` at every degree `x`, for two buffers of
  different horizons, the same relation holds for the lowering sums;
* `iterate_leveled`: if `X` is `leveled` at `0` with the weights `λ`, `μ`, then `Y_n` is `leveled` at
  `n`;
* `iterate_identity`: if moreover `E` kills `X`, the shifts are at most `s` and `λ + μ + 1 < b`, then
  for all `n` and `d`

      (E Y_{n+1})[d] + ((n+1)² + (n+1) · μ) · Y_n[d] ≐ ((n+1) · (λ+1)) · Y_n[d],

  that is `E F^{n+1} X = (n+1) (λ - μ - n) F^n X`, written without subtraction.

The statements are for arbitrary terms in an arbitrary context.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueIterate

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul subst_qzero canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qadd_congr qmul_congr qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalSumAlgebra (qadd_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalCoefficientScaling (qmul_add)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiColumn (rowVanishes subst_rowVanishes vanishes_at columnDerived)
open SourceCoefficientReductionSemiEuler
  (digitScalar eulerCoefficient sum_pair_add leftData rightData left_data_at right_data_at)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts)
open SourceCoefficientReductionUniqueCommutator
open SourceCoefficientReductionUniqueCommutatorSum (supportFree subst_supportFree rowsFree)
open SourceCoefficientReductionUniqueDiagonalCell (scaled_add)
open SourceCoefficientReductionUniqueDigitMoves (moveShift subst_moveShift)
open SourceCoefficientReductionUniqueLoweredWeight
open SourceCoefficientReductionUniqueLowering
open SourceCoefficientReductionUniqueMoveCells (shiftOf)
open SourceCoefficientReductionUniqueWeight
  (digitBody digitData digit_body_at colourDigits subst_colourDigits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Natural multiples of a Gaussian code -/

/-- The product of the code of the natural number `p` with `V`. -/
def multiple (p V : PTm n) : PTm n := qmul (signed p zero) V

ipra_subst multiple [GaussianRationalHorner.subst_qmul, subst_signed, ConciseIPRA.PTm.subst_zero]

theorem multiple_congr {p p' V V' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (hV : Γ ⊢[PRAAx] V ≐ V') :
    Γ ⊢[PRAAx] multiple p V ≐ multiple p' V' :=
  qmul_congr (signed_congr_parts hp (.eqRefl zero)) hV

theorem multiple_null {p V : PTm n} (hV : Γ ⊢[PRAAx] V ≐ qzero) : Γ ⊢[PRAAx] multiple p V ≐ qzero :=
  (qmul_congr (.eqRefl _) hV).eqTrans (qmul_zero_right _)

theorem multiple_add (p p' V : PTm n) :
    Γ ⊢[PRAAx] qadd (multiple p V) (multiple p' V) ≐ multiple (p + p') V := scaled_add p p' V

theorem zero_sum : Γ ⊢[PRAAx] qadd (qzero : PTm n) qzero ≐ qzero := qzero_add _ qzero_canonical

/-- If `x + p V = y + p' V` and `y + q V = q' V`, then `x + (p + q + j) V = (p' + q' + j) V`. -/
private theorem combine (x y V p p' q q' j P Q : PTm n)
    (first : Γ ⊢[PRAAx] qadd x (multiple p V) ≐ qadd y (multiple p' V))
    (second : Γ ⊢[PRAAx] qadd y (multiple q V) ≐ multiple q' V)
    (hP : Γ ⊢[PRAAx] P ≐ p + (q + j)) (hQ : Γ ⊢[PRAAx] Q ≐ q' + (p' + j)) :
    Γ ⊢[PRAAx] qadd x (multiple P V) ≐ multiple Q V := by
  have split : Γ ⊢[PRAAx] qadd x (multiple P V) ≐ qadd (qadd x (multiple p V)) (multiple (q + j) V) :=
    (qadd_congr (.eqRefl x) ((multiple_congr hP (.eqRefl V)).eqTrans (multiple_add p (q + j) V).eqSymm)).eqTrans
      (qadd_associative _ _ _).eqSymm
  have moved : Γ ⊢[PRAAx] qadd (multiple p' V) (multiple (q + j) V) ≐
      qadd (multiple q V) (multiple (p' + j) V) :=
    (multiple_add _ _ V).eqTrans ((multiple_congr (by ipra_ring) (.eqRefl V)).eqTrans (multiple_add _ _ V).eqSymm)
  exact split.eqTrans
    ((qadd_congr first (.eqRefl _)).eqTrans
      ((qadd_associative _ _ _).eqTrans
        ((qadd_congr (.eqRefl y) moved).eqTrans
          ((qadd_associative _ _ _).eqSymm.eqTrans
            ((qadd_congr second (.eqRefl _)).eqTrans
              ((multiple_add _ _ V).eqTrans (multiple_congr hQ.eqSymm (.eqRefl V))))))))

/-! ## The lowering sum preserves a linear relation between two buffers -/

/-- `A[x] + α · B[x] = β · B[x]` at every degree `x ≤ N`, for a buffer `A` of horizon `N` and a buffer
`B` of horizon `M`. -/
def relationRow (A N B M α β : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    qadd (exponentCoefficient (Syn.shift A) (Syn.shift N) (var 0))
        (multiple (Syn.shift α) (exponentCoefficient (Syn.shift B) (Syn.shift M) (var 0))) ≐
      multiple (Syn.shift β) (exponentCoefficient (Syn.shift B) (Syn.shift M) (var 0)))

ipra_subst relationRow [subst_up_shift', subst_lt, subst_exponentCoefficient, GaussianRationalHorner.subst_qadd,
  subst_multiple, ConciseIPRA.PTm.subst_succ]

/-- Read the relation at a degree; above the larger horizon `N` all coefficients are zero. -/
theorem relation_at (A N B M α β x : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] relationRow A N B M α β) :
    Γ ⊢[PRAAx] qadd (exponentCoefficient A N x) (multiple α (exponentCoefficient B M x)) ≐
      multiple β (exponentCoefficient B M x) := by
  refine .orE (lt_or_le N x) ?_ ?_
  · have hB : lt N x :: Γ ⊢[PRAAx] exponentCoefficient B M x ≐ qzero :=
      exponent_outside B M x (lt_of_le_of_lt hMN.wk Prf.hyp0)
    exact (qadd_congr (exponent_outside A N x Prf.hyp0) (multiple_null hB)).eqTrans
      (zero_sum.eqTrans (multiple_null hB).eqSymm)
  · have inside : le x N :: Γ ⊢[PRAAx] lt x (succ N) := Order.lt_succ_of_le Prf.hyp0
    have h' : le x N :: Γ ⊢[PRAAx] relationRow A N B M α β := h.wk
    ipra_elim h' at x with [inside] using [relationRow, subst_exponentCoefficient,
      GaussianRationalHorner.subst_qadd, subst_multiple, ConciseIPRA.PTm.subst_succ]

private theorem scale_left (c u e : PTm n) : Γ ⊢[PRAAx] qmul c (qmul u e) ≐ qmul u (qmul c e) :=
  (qmul_associative c u e).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative c u) (.eqRefl e)).eqTrans (qmul_associative u c e))

private theorem pull_multiple (c s p x : PTm n) :
    Γ ⊢[PRAAx] qmul c (qmul s (multiple p x)) ≐ multiple p (qmul c (qmul s x)) :=
  (qmul_congr (.eqRefl c) (scale_left s _ x)).eqTrans (scale_left c _ (qmul s x))

private theorem term_relation (A N B M b Rc τ k d α β a : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] relationRow A N B M α β) :
    Γ ⊢[PRAAx] qadd (loweringTerm A N b Rc τ k d a) (multiple α (loweringTerm B M b Rc τ k d a)) ≐
      multiple β (loweringTerm B M b Rc τ k d a) := by
  unfold loweringTerm eulerCoefficient
  exact (qadd_congr (.eqRefl _) (pull_multiple _ _ α _).eqSymm).eqTrans
    ((qmul_add _ _ _).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (qmul_add _ _ _).eqSymm).eqTrans
        ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (relation_at A N B M α β _ hMN h))).eqTrans
          (pull_multiple _ _ β _))))

private theorem term_relation_body (A N B M b Rc τ k d α β a : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] relationRow A N B M α β) :
    Γ ⊢[PRAAx] qadd
        (inst2 (leftData loweringBody) a
          (pairT (loweringData A N b Rc τ k d) (pairT (signed α zero) (loweringData B M b Rc τ k d))))
        (inst2 (rightData (multiplyBody loweringBody)) a
          (pairT (loweringData A N b Rc τ k d) (pairT (signed α zero) (loweringData B M b Rc τ k d)))) ≐
      inst2 (multiplyBody loweringBody) a (pairT (signed β zero) (loweringData B M b Rc τ k d)) :=
  (qadd_congr ((left_data_at _ _ _ a).eqTrans (lowering_body_at A N b Rc τ k d a))
      ((right_data_at _ _ _ a).eqTrans
        ((multiply_body_at loweringBody _ a _).eqTrans
          (qmul_congr (.eqRefl _) (lowering_body_at B M b Rc τ k d a))))).eqTrans
    ((term_relation A N B M b Rc τ k d α β a hMN h).eqTrans
      ((multiply_body_at loweringBody _ a _).eqTrans
        (qmul_congr (.eqRefl _) (lowering_body_at B M b Rc τ k d a))).eqSymm)

/-- A linear relation between the coefficients of two buffers holds for their lowering sums. -/
theorem lowering_sum_relation (A N B M b Rc τ k q d α β : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] relationRow A N B M α β) :
    Γ ⊢[PRAAx] qadd (loweringSum A N b Rc τ k q d) (multiple α (loweringSum B M b Rc τ k q d)) ≐
      multiple β (loweringSum B M b Rc τ k q d) := by
  have terms : Γ ⊢[PRAAx] termsEqual
      (GaussianRationalFiniteSum.addBody (leftData loweringBody) (rightData (multiplyBody loweringBody)))
      (multiplyBody loweringBody) q
      (pairT (loweringData A N b Rc τ k d) (pairT (signed α zero) (loweringData B M b Rc τ k d)))
      (pairT (signed β zero) (loweringData B M b Rc τ k d)) := by
    unfold termsEqual
    ipra_enter [ha] with [hMN, h] using [subst_relationRow, subst_loweringData, subst_pairT, subst_signed,
      subst_le, ConciseIPRA.PTm.subst_zero]
    exact term_relation_body _ _ _ _ _ _ _ _ _ _ _ (var 0) hMN h
  exact (qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_multiply loweringBody _ q _).eqSymm).eqTrans
    ((sum_pair_add loweringBody (multiplyBody loweringBody) q _ _).eqTrans
      ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
        (GaussianRationalFiniteSum.sum_multiply loweringBody _ q _)))

/-- The lowering sum of a buffer without coefficients is zero. -/
theorem lowering_sum_null (Z N b Rc τ k q d : PTm n) (h : Γ ⊢[PRAAx] rowVanishes Z N) :
    Γ ⊢[PRAAx] loweringSum Z N b Rc τ k q d ≐ qzero := by
  refine sum_zero_of_terms loweringBody q _ ?_
  unfold zeroTerms
  ipra_enter [ha] with [h] using [subst_rowVanishes, subst_loweringData]
  exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
    (lowering_term_null _ _ _ _ _ _ _ (var 0) (vanishes_at _ _ _ h))

/-! ## The iterates -/

/-- The horizon of the iterate `m`. -/
def iterateHorizon (H s m : PTm n) : PTm n := H + m * s

ipra_subst iterateHorizon [PTm.subst_add, PTm.subst_mul]

/-- The data of the iterates. -/
def iterateData (X H s b Rc τ k q : PTm n) : PTm n :=
  pairT X (pairT H (pairT s (pairT b (pairT Rc (pairT τ (pairT k q))))))

ipra_subst iterateData [subst_pairT]

private def field (x : PTm n) : Fin 8 → PTm n := pairVectorField 7 x

@[simp] private theorem subst_field {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) (j : Fin 8) :
    Syn.subst σ (field x j) = field (Syn.subst σ x) j := subst_pairVectorField σ 7 x j

private theorem field_at (X H s b Rc τ k q : PTm n) (j : Fin 8) :
    Γ ⊢[PRAAx] field (iterateData X H s b Rc τ k q) j ≐ ![X, H, s, b, Rc, τ, k, q] j :=
  pairVectorField_eq 7 ![X, H, s, b, Rc, τ, k, q] (.eqRefl _) j

private def iterateStep : PTm 3 :=
  loweredRow (var 1) (iterateHorizon (field (var 2) 1) (field (var 2) 2) (var 0))
    (iterateHorizon (field (var 2) 1) (field (var 2) 2) (succ (var 0))) (field (var 2) 3) (field (var 2) 4)
    (field (var 2) 5) (field (var 2) 6) (field (var 2) 7)

private def iterateRec : PR 2 := rec2 (field (var 0) 0) iterateStep

/-- The buffer `F^m X` of horizon `iterateHorizon H s m`, for the column-lowering operator `F` of the
colour `τ` and the columns `k`, `k + 1` over the rows below `q`. -/
def iterate (X H s b Rc τ k q m : PTm n) : PTm n := ap2 iterateRec m (iterateData X H s b Rc τ k q)

ipra_subst iterate [subst_ap2, subst_iterateData]

theorem iterate_zero (X H s b Rc τ k q : PTm n) : Γ ⊢[PRAAx] iterate X H s b Rc τ k q zero ≐ X := by
  refine (rec2_zero (field (var 0) 0) iterateStep _).eqTrans ?_
  simp only [subst_field, Syn.subst_var, Matrix.cons_val_zero]
  exact field_at X H s b Rc τ k q 0

theorem lowered_row_congr {C C' N N' L L' b b' Rc Rc' τ τ' k k' q q' : PTm n} (hC : Γ ⊢[PRAAx] C ≐ C')
    (hN : Γ ⊢[PRAAx] N ≐ N') (hL : Γ ⊢[PRAAx] L ≐ L') (hb : Γ ⊢[PRAAx] b ≐ b') (hR : Γ ⊢[PRAAx] Rc ≐ Rc')
    (hτ : Γ ⊢[PRAAx] τ ≐ τ') (hk : Γ ⊢[PRAAx] k ≐ k') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] loweredRow C N L b Rc τ k q ≐ loweredRow C' N' L' b' Rc' τ' k' q' := by
  ipra_congr (loweredRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hC, hN, hL, hb, hR, hτ, hk, hq] using [subst_loweredRow]

theorem iterate_succ (X H s b Rc τ k q m : PTm n) :
    Γ ⊢[PRAAx] iterate X H s b Rc τ k q (succ m) ≐
      loweredRow (iterate X H s b Rc τ k q m) (iterateHorizon H s m) (iterateHorizon H s (succ m)) b Rc τ k q := by
  refine (rec2_succ (field (var 0) 0) iterateStep m _).eqTrans ?_
  simp only [iterateStep, subst_loweredRow, subst_iterateHorizon, subst_field, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have f (j : Fin 8) := field_at (Γ := Γ) X H s b Rc τ k q j
  exact lowered_row_congr (.eqRefl _) (congrAdd (f 1) (congrMul (.eqRefl _) (f 2)))
    (congrAdd (f 1) (congrMul (.eqRefl _) (f 2))) (f 3) (f 4) (f 5) (f 6) (f 7)

private theorem coefficient_buffer (N e : PTm n) {C C' : PTm n} (h : Γ ⊢[PRAAx] C ≐ C') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C' N e := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [h, .eqRefl N, .eqRefl e]
    using [subst_exponentCoefficient]

/-- The coefficient of degree `e` of the iterate `m`. -/
def iterateCoefficient (X H s b Rc τ k q m e : PTm n) : PTm n :=
  exponentCoefficient (iterate X H s b Rc τ k q m) (iterateHorizon H s m) e

ipra_subst iterateCoefficient [subst_exponentCoefficient, subst_iterate, subst_iterateHorizon]

theorem iterate_coefficient_zero (X H s b Rc τ k q e : PTm n) :
    Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q zero e ≐ exponentCoefficient X H e := by
  have hN : Γ ⊢[PRAAx] iterateHorizon H s zero ≐ H := by unfold iterateHorizon; ipra_ring
  unfold iterateCoefficient
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
    with [iterate_zero X H s b Rc τ k q, hN, .eqRefl e] using [subst_exponentCoefficient]

/-- Every shift of a row below `q` is at most `s`. -/
def shiftsBounded (s b k q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    le (moveShift (Syn.shift b) (pairT (var 0) (Syn.shift k)) (pairT (var 0) (succ (Syn.shift k)))) (Syn.shift s))

ipra_subst shiftsBounded [subst_up_shift', subst_lt, subst_le, subst_moveShift, subst_pairT,
  ConciseIPRA.PTm.subst_succ]

theorem shifts_bounded_at (s b k q a : PTm n) (h : Γ ⊢[PRAAx] shiftsBounded s b k q) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] le (shiftOf b k a) s := by
  ipra_elim h at a with [ha] using [shiftsBounded, subst_le, subst_moveShift, subst_pairT,
    ConciseIPRA.PTm.subst_succ]

theorem iterate_covered (H s b k q m : PTm n) (h : Γ ⊢[PRAAx] shiftsBounded s b k q) :
    Γ ⊢[PRAAx] shiftsCovered (iterateHorizon H s m) (iterateHorizon H s (succ m)) b k q := by
  unfold shiftsCovered
  ipra_enter [ha] with [h] using [subst_shiftsBounded, subst_iterateHorizon, ConciseIPRA.PTm.subst_succ]
  exact le_congr (.eqRefl _) (by unfold iterateHorizon; ipra_ring)
    (add_le_add_left _ (shifts_bounded_at _ _ _ _ (var 0) h ha))

/-- The coefficient of degree `e` of the next iterate is the lowering sum of the previous one. -/
theorem iterate_coefficient_succ (X H s b Rc τ k q m e : PTm n) (h : Γ ⊢[PRAAx] shiftsBounded s b k q) :
    Γ ⊢[PRAAx] iterateCoefficient X H s b Rc τ k q (succ m) e ≐
      loweringSum (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k q e :=
  (coefficient_buffer _ e (iterate_succ X H s b Rc τ k q m)).eqTrans
    (lowered_row_coefficient _ _ _ b Rc τ k q e (iterate_covered H s b k q m h))

/-! ## The level of the iterates -/

private theorem leveled_congr (b Rc τ k q m lam mu : PTm n) {Y Y' N N' : PTm n}
    (hY : Γ ⊢[PRAAx] Y ≐ Y') (hN : Γ ⊢[PRAAx] N ≐ N') (h : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu) :
    Γ ⊢[PRAAx] leveled Y' N' b Rc τ k q m lam mu := by
  ipra_eqSubsts (leveled (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) :
      Fm PTm 10) with [hY, hN, .eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k, .eqRefl q, .eqRefl m, .eqRefl lam,
        .eqRefl mu] from h using [subst_leveled]

private def leveledSyntax (Y N b Rc τ k q m lam mu : PTm n) : BFm n :=
  .all (succ N) (.imp (.not (.eq (exponentCoefficient (Syn.shift Y) (Syn.shift N) (var 0)) qzero))
    (.and
      (.eq (colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q) (var 0) +
        Syn.shift m) (Syn.shift lam))
      (.eq (colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (succ (Syn.shift k)) (Syn.shift q) (var 0))
        (Syn.shift mu + Syn.shift m))))

private theorem leveled_formula (Y N b Rc τ k q m lam mu : PTm n) :
    formula (leveledSyntax Y N b Rc τ k q m lam mu) = leveled Y N b Rc τ k q m lam mu := rfl

/-- If `X` has the weights `λ`, `μ`, the iterate `m` is leveled at `m`. -/
theorem iterate_leveled (X H s b Rc τ k q lam mu m : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu) :
    Γ ⊢[PRAAx] leveled (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k q m lam mu := by
  let P : Fm PTm (n + 1) := leveled
    (iterate (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k)
      (Syn.shift q) (var 0))
    (iterateHorizon (Syn.shift H) (Syn.shift s) (var 0)) (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k)
    (Syn.shift q) (var 0) (Syn.shift lam) (Syn.shift mu)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, subst_leveled, subst_iterate, subst_iterateHorizon, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact leveled_congr _ _ _ _ _ _ _ _ (iterate_zero X H s b Rc τ k q).eqSymm
      (by unfold iterateHorizon; ipra_ring) level
  have hb' : P :: Γ.map Fm.shift ⊢[PRAAx] Syn.shift b ≐ succ (pred (Syn.shift b)) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] using hb.shift.wk
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simp only [P, subst_leveled, subst_iterate, subst_iterateHorizon, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    exact leveled_congr _ _ _ _ _ _ _ _ (iterate_succ _ _ _ _ _ _ _ _ (var 0)).eqSymm (.eqRefl _)
      (lowered_leveled _ _ _ _ _ _ _ _ _ _ _ hb' (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0))
  have all := induction_of_formula _ (leveled_formula _ _ _ _ _ _ _ _ _ _) h0 hs
  rw [leveled_formula] at all
  simpa only [subst_leveled, subst_iterate, subst_iterateHorizon, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE m

/-! ## The bound on the digits -/

/-- A digit at a label of a row below `q` of the colour `τ` is at most the multiplicity. -/
theorem digit_le_colour_digits (b Rc τ k q e a : PTm n) (ha : Γ ⊢[PRAAx] lt a q)
    (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ) : Γ ⊢[PRAAx] le (dg b (pairT a k) e) (colourDigits b Rc τ k q e) :=
  le_congr ((digit_body_at b Rc τ k e a).eqTrans
      ((congrMul (eqb_of_eq hc) (.eqRefl _)).eqTrans (one_mul _))) (.eqRefl _)
    (term_le_sum digitBody (x := digitData b Rc τ k e) ha)

private theorem free_at (Y N b Rc τ k q m lam mu e a : PTm n)
    (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient Y N e ≐ qzero)) (ha : Γ ⊢[PRAAx] lt a q)
    (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ) :
    Γ ⊢[PRAAx] lt (succ (dg b (pairT a k) e)) b ⋏ lt (succ (dg b (pairT a (succ k)) e)) b := by
  have weight := leveled_at Y N b Rc τ k q m lam mu e level hx
  have w1 := weight.andE₁
  have w2 := weight.andE₂
  have d1 := digit_le_colour_digits b Rc τ k q e a ha hc
  have d2 := digit_le_colour_digits b Rc τ (succ k) q e a ha hc
  have m1 : Γ ⊢[PRAAx] le m lam := le_congr (.eqRefl m) w1 (le_add_left m _)
  refine .andI ?_ ?_
  · exact lt_of_le_of_lt (Common.succ_le_succ
      (le_trans d1 (le_trans (le_congr (.eqRefl _) w1 (le_add_right _ m)) (le_add_right lam mu)))) room
  · exact lt_of_le_of_lt (Common.succ_le_succ
      (le_trans d2 (le_congr w2.eqSymm (add_comm mu lam) (add_le_add_left mu m1)))) room

/-- A leveled buffer whose two weights add up to less than `b - 1` satisfies the digit bound of the
commutator. -/
theorem leveled_free (Y N b Rc τ k q m lam mu : PTm n) (level : Γ ⊢[PRAAx] leveled Y N b Rc τ k q m lam mu)
    (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b) : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q := by
  unfold supportFree rowsFree
  ipra_enter [he, hx, ha, hc] with [level, room] using [subst_leveled, subst_lt, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ, subst_neg, subst_exponentCoefficient, subst_qzero, subst_entry, dg, pw, subst_ap2,
    subst_pairT]
  exact free_at _ _ _ _ _ _ _ _ _ _ (var 1) (var 0) level room hx ha hc

/-! ## The identity -/

/-- The scalar `(m + 1)² + (m + 1) · μ`. -/
def leftScalar (mu m : PTm n) : PTm n := succ m * succ m + succ m * mu

/-- The scalar `(m + 1) · (λ + 1)`. -/
def rightScalar (lam m : PTm n) : PTm n := succ m * succ lam

ipra_subst leftScalar [PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ]
ipra_subst rightScalar [PTm.subst_mul, ConciseIPRA.PTm.subst_succ]

/-- The identity `E Y_{m+1} + ((m+1)² + (m+1) μ) · Y_m = ((m+1)(λ+1)) · Y_m` at every degree up to the
horizon of `Y_{m+1}`. -/
def iterateLaw (X H s b Rc τ k q lam mu m : PTm n) : Fm PTm n :=
  relationRow
    (columnDerived (iterate X H s b Rc τ k q (succ m)) (iterateHorizon H s (succ m)) b Rc τ k q)
    (iterateHorizon H s (succ m)) (iterate X H s b Rc τ k q m) (iterateHorizon H s m) (leftScalar mu m)
    (rightScalar lam m)

ipra_subst iterateLaw [subst_relationRow, subst_columnDerived, subst_iterate, subst_iterateHorizon,
  subst_leftScalar, subst_rightScalar, ConciseIPRA.PTm.subst_succ]

private def relationSyntax (A N B M α β : PTm n) : BFm n :=
  .all (succ N)
    (.eq (qadd (exponentCoefficient (Syn.shift A) (Syn.shift N) (var 0))
        (multiple (Syn.shift α) (exponentCoefficient (Syn.shift B) (Syn.shift M) (var 0))))
      (multiple (Syn.shift β) (exponentCoefficient (Syn.shift B) (Syn.shift M) (var 0))))

private theorem relation_formula (A N B M α β : PTm n) :
    formula (relationSyntax A N B M α β) = relationRow A N B M α β := rfl

private theorem derived_buffer (N b Rc τ k q : PTm n) {C C' : PTm n} (h : Γ ⊢[PRAAx] C ≐ C') :
    Γ ⊢[PRAAx] columnDerived C N b Rc τ k q ≐ columnDerived C' N b Rc τ k q := by
  ipra_congr (columnDerived (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [h, .eqRefl N, .eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k, .eqRefl q] using [subst_columnDerived]

theorem horizon_mono (H s m : PTm n) : Γ ⊢[PRAAx] le (iterateHorizon H s m) (iterateHorizon H s (succ m)) :=
  le_of_eq_add (d := s) (by unfold iterateHorizon; ipra_ring)

/-- One application of the commutator to the iterate `m`, for a degree `d`: given the coefficient
relation of the lowering sum of `E Y_m`, the identity at `m`. -/
private theorem law_at (X H s b Rc τ k q lam mu m q' j p d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (lowered : Γ ⊢[PRAAx] qadd
        (loweringSum (columnDerived (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k q)
          (iterateHorizon H s m) b Rc τ k q d)
        (multiple p (iterateCoefficient X H s b Rc τ k q m d)) ≐
      multiple q' (iterateCoefficient X H s b Rc τ k q m d))
    (hP : Γ ⊢[PRAAx] leftScalar mu m ≐ (mu + m) + (p + j))
    (hQ : Γ ⊢[PRAAx] rightScalar lam m + m ≐ q' + (lam + j)) :
    Γ ⊢[PRAAx] qadd
        (exponentCoefficient (columnDerived (iterate X H s b Rc τ k q (succ m)) (iterateHorizon H s (succ m)) b Rc
          τ k q) (iterateHorizon H s (succ m)) d)
        (multiple (leftScalar mu m) (iterateCoefficient X H s b Rc τ k q m d)) ≐
      multiple (rightScalar lam m) (iterateCoefficient X H s b Rc τ k q m d) := by
  have levelM := iterate_leveled X H s b Rc τ k q lam mu m hb level
  have comm := commutator (iterate X H s b Rc τ k q m) (iterateHorizon H s m) (iterateHorizon H s (succ m)) b Rc τ
    k q d hb (leveled_free _ _ _ _ _ _ _ _ _ _ levelM room) (iterate_covered H s b k q m shifts)
  have same := coefficient_buffer (Γ := Γ) (iterateHorizon H s (succ m)) d
    (derived_buffer (iterateHorizon H s (succ m)) b Rc τ k q (iterate_succ X H s b Rc τ k q m))
  have comm' : Γ ⊢[PRAAx] qadd
        (exponentCoefficient (columnDerived (iterate X H s b Rc τ k q (succ m)) (iterateHorizon H s (succ m)) b Rc
          τ k q) (iterateHorizon H s (succ m)) d)
        (multiple (colourDigits b Rc τ (succ k) q d) (iterateCoefficient X H s b Rc τ k q m d)) ≐
      qadd (loweringSum (columnDerived (iterate X H s b Rc τ k q m) (iterateHorizon H s m) b Rc τ k q)
          (iterateHorizon H s m) b Rc τ k q d)
        (multiple (colourDigits b Rc τ k q d) (iterateCoefficient X H s b Rc τ k q m d)) :=
    (qadd_congr same (.eqRefl _)).eqTrans comm
  refine .orE (eq_or_ne (iterateCoefficient X H s b Rc τ k q m d) qzero) ?_ ?_
  · have h0 : (iterateCoefficient X H s b Rc τ k q m d ≐ qzero) :: Γ ⊢[PRAAx]
        iterateCoefficient X H s b Rc τ k q m d ≐ qzero := Prf.hyp0
    have out (t : PTm n) := multiple_null (p := t) h0
    have l1 := (qadd_congr (.eqRefl _) (out p)).eqSymm.eqTrans (lowered.wk.eqTrans (out q'))
    exact (qadd_congr (.eqRefl _) ((out _).eqTrans (out _).eqSymm)).eqTrans
      (comm'.wk.eqTrans ((qadd_congr (.eqRefl _) (out _)).eqTrans (l1.eqTrans (out _).eqSymm)))
  · have live : neg (iterateCoefficient X H s b Rc τ k q m d ≐ qzero) :: Γ ⊢[PRAAx]
        neg (exponentCoefficient (iterate X H s b Rc τ k q m) (iterateHorizon H s m) d ≐ qzero) := Prf.hyp0
    have weight := leveled_at _ _ b Rc τ k q m lam mu d levelM.wk live
    have w1 := weight.andE₁
    have w2 := weight.andE₂
    refine combine _ _ _ _ _ _ _ j _ _ comm'.wk lowered.wk (hP.wk.eqTrans (congrAdd w2.eqSymm (.eqRefl _))) ?_
    refine add_right_cancel (c := m) (hQ.wk.eqTrans ?_)
    ipra_lc -natEq w1

private theorem law_zero (X H s b Rc τ k q lam mu : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) :
    Γ ⊢[PRAAx] iterateLaw X H s b Rc τ k q lam mu zero := by
  have killed' : Γ ⊢[PRAAx] rowVanishes
      (columnDerived (iterate X H s b Rc τ k q zero) (iterateHorizon H s zero) b Rc τ k q)
      (iterateHorizon H s zero) := by
    have hN : Γ ⊢[PRAAx] H ≐ iterateHorizon H s zero := by unfold iterateHorizon; ipra_ring
    ipra_eqSubsts (rowVanishes (columnDerived (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (var 1) :
        Fm PTm 7) with [(iterate_zero X H s b Rc τ k q).eqSymm, hN, .eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k,
          .eqRefl q] from killed using [subst_rowVanishes, subst_columnDerived]
  unfold iterateLaw relationRow
  ipra_enter [hd] with [hb, shifts, room, level, killed'] using [subst_shiftsBounded, subst_leveled, subst_lt,
    subst_rowVanishes, subst_columnDerived, subst_iterate, subst_iterateHorizon, subst_leftScalar,
    subst_rightScalar, PTm.subst_add, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  refine law_at _ _ _ _ _ _ _ _ _ _ zero zero one zero (var 0) hb shifts room level ?_ ?_ ?_
  · exact (qadd_congr (lowering_sum_null _ _ _ _ _ _ _ (var 0) killed') (.eqRefl _)).eqTrans
      (qzero_add _ (qmul_canonical _ _))
  · unfold leftScalar; ipra_ring
  · unfold rightScalar; ipra_ring

private theorem law_succ_at (X H s b Rc τ k q lam mu m d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (ih : Γ ⊢[PRAAx] iterateLaw X H s b Rc τ k q lam mu m) :
    Γ ⊢[PRAAx] qadd
        (exponentCoefficient (columnDerived (iterate X H s b Rc τ k q (succ (succ m)))
          (iterateHorizon H s (succ (succ m))) b Rc τ k q) (iterateHorizon H s (succ (succ m))) d)
        (multiple (leftScalar mu (succ m)) (iterateCoefficient X H s b Rc τ k q (succ m) d)) ≐
      multiple (rightScalar lam (succ m)) (iterateCoefficient X H s b Rc τ k q (succ m) d) := by
  have lowered := lowering_sum_relation _ _ _ _ b Rc τ k q d _ _ (horizon_mono H s m) ih
  have read := iterate_coefficient_succ X H s b Rc τ k q m d shifts
  refine law_at X H s b Rc τ k q lam mu (succ m) (rightScalar lam m) (succ (succ m)) (leftScalar mu m) d hb shifts
    room level ((qadd_congr (.eqRefl _) (multiple_congr (.eqRefl _) read)).eqTrans
      (lowered.eqTrans (multiple_congr (.eqRefl _) read.eqSymm))) ?_ ?_
  · unfold leftScalar; ipra_ring
  · unfold rightScalar; ipra_ring

private theorem law_succ (X H s b Rc τ k q lam mu m : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (ih : Γ ⊢[PRAAx] iterateLaw X H s b Rc τ k q lam mu m) :
    Γ ⊢[PRAAx] iterateLaw X H s b Rc τ k q lam mu (succ m) := by
  unfold iterateLaw relationRow
  ipra_enter [hd] with [hb, shifts, room, level, ih] using [subst_shiftsBounded, subst_leveled, subst_lt,
    subst_iterateLaw, subst_columnDerived, subst_iterate, subst_iterateHorizon, subst_leftScalar,
    subst_rightScalar, PTm.subst_add, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact law_succ_at _ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts room level ih

/-- The identity `iterateLaw` for every `m`. -/
theorem iterate_law (X H s b Rc τ k q lam mu m : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) :
    Γ ⊢[PRAAx] iterateLaw X H s b Rc τ k q lam mu m := by
  let P : Fm PTm (n + 1) := iterateLaw (Syn.shift X) (Syn.shift H) (Syn.shift s) (Syn.shift b) (Syn.shift Rc)
    (Syn.shift τ) (Syn.shift k) (Syn.shift q) (Syn.shift lam) (Syn.shift mu) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_iterateLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      law_zero X H s b Rc τ k q lam mu hb shifts room level killed
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_iterateLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hb, shifts, room, level] using [subst_shiftsBounded, subst_leveled, subst_lt,
      PTm.subst_add, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact law_succ _ _ _ _ _ _ _ _ _ _ (var 0) hb shifts room level ih
  have all : Γ ⊢[PRAAx] .all P := induction_of_formula _ (relation_formula _ _ _ _ _ _) h0 (step1_of_all step)
  simpa only [P, subst_iterateLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

/-- For a buffer `X` of the weights `λ`, `μ` that is killed by the raising derivation `E`, with
`λ + μ + 1 < b` and all shifts at most `s`: for every `m` and every degree `d`,
`(E F^{m+1} X)[d] + ((m+1)² + (m+1) μ) · (F^m X)[d] = ((m+1)(λ+1)) · (F^m X)[d]`. -/
theorem iterate_identity (X H s b Rc τ k q lam mu m d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBounded s b k q) (room : Γ ⊢[PRAAx] lt (succ (lam + mu)) b)
    (level : Γ ⊢[PRAAx] leveled X H b Rc τ k q zero lam mu)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k q) H) :
    Γ ⊢[PRAAx] qadd
        (exponentCoefficient (columnDerived (iterate X H s b Rc τ k q (succ m)) (iterateHorizon H s (succ m)) b Rc
          τ k q) (iterateHorizon H s (succ m)) d)
        (multiple (succ m * succ m + succ m * mu) (iterateCoefficient X H s b Rc τ k q m d)) ≐
      multiple (succ m * succ lam) (iterateCoefficient X H s b Rc τ k q m d) :=
  relation_at _ _ _ _ _ _ d (horizon_mono H s m) (iterate_law X H s b Rc τ k q lam mu m hb shifts room level killed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueIterate
