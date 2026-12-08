import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueDigitMoves
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn

/-!
# The column-lowering operator of one colour on coefficient buffers

For a radix `b`, a list `Rc` of row colours, a colour `τ` and a column ordinal `k`, the
column-lowering operator over the rows below `q` is

    F^τ_k = Σ_{a < q, Rc[a] = τ} x_{a,k+1} ∂/∂x_{a,k}.

It sends the monomial of degree `e` to the sum over `a` of `dg b (pairT a k) e` times the monomial of
degree `e + δ_a`, `δ_a = moveShift b (pairT a k) (pairT a (k + 1)) = b ^ pairT a (k + 1) - b ^ pairT a k`.
So the coefficient of degree `d` of the image of a buffer `C` of horizon `N` is

    loweringSum C N b Rc τ k q d = Σ_{a < q} [Rc[a] = τ] · [dg b (pairT a (k + 1)) d > 0] ·
        dg b (pairT a k) (d - δ_a) · C[d - δ_a].

The bit `[dg b (pairT a (k + 1)) d > 0]` says that the monomial of degree `d` contains the variable
`x_{a,k+1}`; without it `d - δ_a` is not the degree of the monomial with one `x_{a,k+1}` replaced by
`x_{a,k}`. It is the adjoint of the column-raising derivation
`SourceCoefficientReductionSemiColumn.columnDerived`, which reads `C` at `d + δ_a`.

Definitions, for arbitrary terms:

* `loweringTerm C N b Rc τ k d a`, the summand of the row `a`;
* `loweringSum C N b Rc τ k q d`, the coefficient of degree `d`;
* `loweredRow C N L b Rc τ k q`, the buffer of horizon `L` with these coefficients. The operator
  raises the degree, so the horizon `L` of the image is a separate parameter.

Proved, for arbitrary terms in an arbitrary context:

* `lowering_body_at`, `lowering_sum_congr`, `lowered_row_inside`: the readers; the coefficient of
  degree `e ≤ L` of `loweredRow` is `loweringSum` at `e`;
* `lowering_term_other_colour`, `lowering_term_absent`: the summand of a row of another colour, and
  of a row whose variable `x_{a,k+1}` does not occur in the degree, is zero;
* `lowering_term_live`: for a row of the colour `τ` whose variable occurs in the degree, the summand
  is `dg b (pairT a k) (d - δ_a)` times the coefficient of `C` at `d - δ_a`;
* `lowering_term_null`: a summand whose coefficient of `C` is zero is zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueLowering

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Signum (sg)
open SourceCoefficientReductionSemiEuler (digitScalar eulerCoefficient subst_eulerCoefficient)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero signed_one)
open SourceCoefficientReductionUniqueDigitMoves (moveShift subst_moveShift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The summand of one row -/

/-- The bit of the row `a` at the degree `d`: the row has the colour `τ` and the monomial of degree
`d` contains the variable `x_{a,k+1}`. -/
def loweringBit (b Rc τ k d a : PTm n) : PTm n := eqb (entry Rc a) τ * sg (dg b (pairT a (succ k)) d)

ipra_subst loweringBit [PTm.subst_mul, subst_eqb, subst_entry, PTm.subst_monus, dg, pw, subst_ap2, subst_pairT,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The summand of the row `a` of the coefficient of degree `d` of the lowering operator applied to
the buffer `C` of horizon `N`. -/
def loweringTerm (C N b Rc τ k d a : PTm n) : PTm n :=
  qmul (signed (loweringBit b Rc τ k d a) zero)
    (eulerCoefficient C N b (pairT a k) (monus d (moveShift b (pairT a k) (pairT a (succ k)))))

ipra_subst loweringTerm [GaussianRationalHorner.subst_qmul, subst_signed, subst_loweringBit,
  subst_eulerCoefficient, subst_moveShift, PTm.subst_monus, subst_pairT, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

theorem lowering_term_congr {C C' N N' b b' Rc Rc' τ τ' k k' d d' a a' : PTm n} (hC : Γ ⊢[PRAAx] C ≐ C')
    (hN : Γ ⊢[PRAAx] N ≐ N') (hb : Γ ⊢[PRAAx] b ≐ b') (hR : Γ ⊢[PRAAx] Rc ≐ Rc') (hτ : Γ ⊢[PRAAx] τ ≐ τ')
    (hk : Γ ⊢[PRAAx] k ≐ k') (hd : Γ ⊢[PRAAx] d ≐ d') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k d a ≐ loweringTerm C' N' b' Rc' τ' k' d' a' := by
  ipra_congr (loweringTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hC, hN, hb, hR, hτ, hk, hd, ha] using [subst_loweringTerm]

/-- The summand of a row of another colour is zero. -/
theorem lowering_term_other_colour (C N b Rc τ k d a : PTm n) (h : Γ ⊢[PRAAx] neg (entry Rc a ≐ τ)) :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k d a ≐ qzero :=
  (qmul_congr ((signed_congr_parts ((congrMul (eqb_of_ne h) (.eqRefl _)).eqTrans (zero_mul _))
    (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)

/-- The summand of a row whose variable `x_{a,k+1}` does not occur in the degree is zero. -/
theorem lowering_term_absent (C N b Rc τ k d a : PTm n)
    (h : Γ ⊢[PRAAx] dg b (pairT a (succ k)) d ≐ zero) :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k d a ≐ qzero :=
  (qmul_congr ((signed_congr_parts
    ((congrMul (.eqRefl (eqb (entry Rc a) τ)) ((Common.congrSg h).eqTrans Signum.sg_zero)).eqTrans (mul_zero _))
    (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)

private theorem one_left (X : PTm n) (hX : Γ ⊢[PRAAx] canonical X) : Γ ⊢[PRAAx] qmul qone X ≐ X :=
  (GaussianRationalFiniteProduct.raw_one_left X).eqTrans (GaussianTranslatedNonconstant.recode_eq X hX)

/-- For a row of the colour `τ` whose variable `x_{a,k+1}` occurs in the degree `d`, the summand is
the digit scalar of `d - δ_a` at the label `pairT a k` times the coefficient of `C` at `d - δ_a`. -/
theorem lowering_term_live (C N b Rc τ k d a : PTm n) (colour : Γ ⊢[PRAAx] entry Rc a ≐ τ)
    (present : Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d)) :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k d a ≐
      eulerCoefficient C N b (pairT a k) (monus d (moveShift b (pairT a k) (pairT a (succ k)))) := by
  have bit : Γ ⊢[PRAAx] loweringBit b Rc τ k d a ≐ one :=
    (congrMul (eqb_of_eq colour)
      ((Common.congrSg ((eq_add_of_le present).eqTrans (succ_add _ _))).eqTrans (Signum.sg_succ _))).eqTrans
      (one_mul one)
  exact (qmul_congr ((signed_congr_parts bit (.eqRefl zero)).eqTrans signed_one) (.eqRefl _)).eqTrans
    (one_left _ (qmul_canonical _ _))

/-- A summand whose coefficient of `C` is zero is zero. -/
theorem lowering_term_null (C N b Rc τ k d a : PTm n)
    (h : Γ ⊢[PRAAx] exponentCoefficient C N (monus d (moveShift b (pairT a k) (pairT a (succ k)))) ≐ qzero) :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k d a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

/-! ## The coefficient of one degree -/

/-- The data of `loweringSum`. -/
def loweringData (C N b Rc τ k d : PTm n) : PTm n :=
  pairT C (pairT N (pairT b (pairT Rc (pairT τ (pairT k d)))))

ipra_subst loweringData [subst_pairT]

/-- The summand program of `loweringSum`. -/
def loweringBody : PTm 2 :=
  loweringTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1))))))
    (fstT (sndT (sndT (sndT (sndT (sndT (var 1))))))) (sndT (sndT (sndT (sndT (sndT (sndT (var 1))))))) (var 0)

theorem lowering_body_at (C N b Rc τ k d a : PTm n) :
    Γ ⊢[PRAAx] inst2 loweringBody a (loweringData C N b Rc τ k d) ≐ loweringTerm C N b Rc τ k d a := by
  simp only [loweringBody, loweringData, inst2, subst_loweringTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT b (pairT Rc (pairT τ (pairT k d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  exact lowering_term_congr (fst_pair C (pairT N (pairT b (pairT Rc (pairT τ (pairT k d)))))) t1.fstE t2.fstE
    t3.fstE t4.fstE t5.fstE t5.sndE (.eqRefl a)

/-- The coefficient of degree `d` of the lowering operator of the colour `τ` and the column `k`,
over the rows below `q`, applied to the buffer `C` of horizon `N`. -/
def loweringSum (C N b Rc τ k q d : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum loweringBody q (loweringData C N b Rc τ k d)

ipra_subst loweringSum [GaussianRationalFiniteSum.subst_sum, subst_loweringData]

theorem lowering_sum_congr (C N b Rc τ k q : PTm n) {d d' : PTm n} (h : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] loweringSum C N b Rc τ k q d ≐ loweringSum C N b Rc τ k q d' := by
  ipra_congr (loweringSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl C, .eqRefl N, .eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k, .eqRefl q, h]
    using [subst_loweringSum]

/-! ## The buffer of the image -/

/-- The data of `loweredRow`. -/
def loweredData (C N L b Rc τ k q : PTm n) : PTm n :=
  pairT C (pairT N (pairT L (pairT b (pairT Rc (pairT τ (pairT k q))))))

ipra_subst loweredData [subst_pairT]

/-- The entry program of `loweredRow`: the entry `j` is the coefficient of degree `L - j`. -/
def loweredBody : PTm 2 :=
  loweringSum (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (sndT (var 1)))))
    (fstT (sndT (sndT (sndT (sndT (var 1)))))) (fstT (sndT (sndT (sndT (sndT (sndT (var 1)))))))
    (fstT (sndT (sndT (sndT (sndT (sndT (sndT (var 1)))))))) (sndT (sndT (sndT (sndT (sndT (sndT (sndT (var 1))))))))
    (monus (fstT (sndT (sndT (var 1)))) (var 0))

/-- The buffer of horizon `L` of the lowering operator applied to the buffer `C` of horizon `N`. -/
def loweredRow (C N L b Rc τ k q : PTm n) : PTm n :=
  sequence loweredBody (succ L) (loweredData C N L b Rc τ k q)

ipra_subst loweredRow [subst_sequence, subst_loweredData, ConciseIPRA.PTm.subst_succ]

theorem lowered_body_at (C N L b Rc τ k q j : PTm n) :
    Γ ⊢[PRAAx] inst2 loweredBody j (loweredData C N L b Rc τ k q) ≐ loweringSum C N b Rc τ k q (monus L j) := by
  simp only [loweredBody, loweredData, inst2, subst_loweringSum, subst_fstT, subst_sndT, PTm.subst_monus,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT L (pairT b (pairT Rc (pairT τ (pairT k q))))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  have t6 := t5.sndE
  ipra_congr (loweringSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (monus (var 7) (var 8)) : PTm 9)
    with [fst_pair C (pairT N (pairT L (pairT b (pairT Rc (pairT τ (pairT k q)))))), t1.fstE, t3.fstE, t4.fstE,
      t5.fstE, t6.fstE, t6.sndE, t2.fstE, .eqRefl j]
    using [subst_loweringSum, PTm.subst_monus]

/-- The coefficient of degree `e ≤ L` of `loweredRow` is the lowering sum at `e`. -/
theorem lowered_row_inside (C N L b Rc τ k q e : PTm n) (he : Γ ⊢[PRAAx] le e L) :
    Γ ⊢[PRAAx] exponentCoefficient (loweredRow C N L b Rc τ k q) L e ≐ loweringSum C N b Rc τ k q e := by
  have h := Order.lt_succ_of_le (Common.monus_le_self (Γ := Γ) L e)
  exact (exponent_inside _ _ _ he).eqTrans
    ((sequence_decode loweredBody h (x := loweredData C N L b Rc τ k q)).eqTrans
      ((lowered_body_at C N L b Rc τ k q _).eqTrans
        (lowering_sum_congr C N b Rc τ k q (Common.monus_monus_of_le he))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueLowering
