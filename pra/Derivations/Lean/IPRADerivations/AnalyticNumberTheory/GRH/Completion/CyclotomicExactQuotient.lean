import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicExactRemainder

/-!
# The quotient of an exact division of `X^(k+1) − 1` by a monic polynomial

Notation: `M` is a Gaussian coefficient list of length `D+1` with leading coefficient one (monic
of degree `D ≥ 1`); `V = cofactor M D k` is the computed quotient of the monic division of
`X^(k+1) − 1` by `M`, a list of `k+3` coefficients (descending order, `V_0` the coefficient of
`X^(k+2)`).

When the division is exact (`zeroRemainder M D k`), `X^(k+1) − 1 = M·V` at every point. Comparing
coefficients of the product (`GaussianRationalPolynomialProductDegree.product_entry_at`, grid
coefficient equality) with those of `X^(k+1) − 1` padded by `D+1` leading zeros:

* `exact_quotient_prefix`: the first `D+1` coefficients of `V` vanish (if `V_j` were the first
  nonzero coefficient with `j ≤ D`, the product would have the nonzero coefficient `V_j` at
  place `j`);
* `exact_quotient_lead`: the coefficient `V_(D+1)` is one (the product has `V_(D+1)` at place
  `D+1`, where `X^(k+1) − 1` has its leading one);
* `quotient_entry_zero`, `quotient_entry_lead`: the same as code equalities (`V` has canonical
  coefficients).

Hypotheses: `1 ≤ D`, `length M = D+1`, `M_0 = 1`, `zeroRemainder M D k`, and `D+1 ≤ k+2` (the
degree of the divisor is at most `k+1`). Nothing else.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul evaluate canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical canonicalCoefficients
  canonical_coefficient_at)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal subst_gridEqual)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_evaluation pad_leading pad_tail subst_leftPad)
open GaussianRationalPolynomialProduct (product product_length subst_product)
open GaussianRationalPolynomialProductDegree (product_entry_at)
open GaussianRationalPolynomialDegree (flag flag_cases first all_zero_of_flag_zero found_of_flag_one
  first_zero_prefix first_nonzero)
open GaussianTranslatedNonconstant (recode recode_congr recode_canonical recode_eq zeroPrefix
  zero_prefix_at)
open GaussianRationalMonicReconstruction (recode_zero)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length zeroRemainder power_product_evaluation
  subst_cofactor subst_zeroRemainder)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Small facts -/

/-- A zero prefix restricts to every shorter prefix. -/
theorem prefix_restrict (V e f : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix V f) (hef : Γ ⊢[PRAAx] le e f) :
    Γ ⊢[PRAAx] zeroPrefix V e := by
  unfold zeroPrefix
  ipra_enter [hi] with [h, hef]
  exact zero_prefix_at _ _ _ h (le_trans hi hef)

/-- The leading coefficient of `X^(k+1) − 1` is one. -/
theorem binomial_lead (k : PTm n) : Γ ⊢[PRAAx] entry (binomial (succ k)) zero ≐ qone := by
  have h0 : Γ ⊢[PRAAx] lt zero (succ (succ k)) := zero_lt_succ _
  exact (CyclotomicProgramBinomialRows.binomial_entry_match k zero h0).eqSymm.eqTrans
    ((CyclotomicProgramBinomialRows.row_list_entry _ _ _ h0).eqTrans
      ((RationalGaussianEmbedding.embed_congr ((CyclotomicProgramBinomialRows.binomial_entry k zero h0).eqTrans
        (CyclotomicProgramBinomialRows.value_top k zero (.eqRefl _)))).eqTrans RationalGaussianEmbedding.embed_one))

/-- A monic factor contributes its leading one at the first nonzero place of the other factor. -/
theorem product_front (M V D d j : PTm n) (lead : Γ ⊢[PRAAx] entry M zero ≐ qone)
    (zp : Γ ⊢[PRAAx] zeroPrefix V j) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] entry (product M V D d) j ≐ recode (entry V j) := by
  have vacuous : Γ ⊢[PRAAx] zeroPrefix M zero := by
    unfold zeroPrefix
    refine .allI (.impI ?_)
    simp only [Syn.shift, PTm.subst_zero]
    exact lt_zero_absurd _ Prf.hyp0
  have a := (entry_congr (.eqRefl (product M V D d)) (zero_add j).eqSymm).eqTrans
    (product_entry_at M V D d zero j vacuous zp (zero_le _) hj)
  exact a.eqTrans ((qmul_congr ((recode_congr lead).eqTrans (recode_eq _ qone_canonical)) (.eqRefl _)).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (recode_canonical _))))

/-! ### The coefficient comparison -/

/-- The product `M·V` and the padded `X^(k+1) − 1` agree at the grid points. -/
theorem exact_grid (M D k : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] length M ≐ succ D)
    (lead : Γ ⊢[PRAAx] entry M zero ≐ qone) (hZero : Γ ⊢[PRAAx] zeroRemainder M D k) :
    Γ ⊢[PRAAx] gridEqual (product M (cofactor M D k) D (succ (succ k)))
      (leftPad (binomial (succ k)) (succ D)) (D+succ (succ k)) := by
  unfold gridEqual
  ipra_enter [hi] with [hD, hM, lead, hZero]
    using [subst_length, subst_entry, GaussianRationalSyntheticDivision.subst_qone, subst_zeroRemainder,
      subst_product, subst_cofactor, subst_leftPad, GaussianRationalPowerMinusOne.subst_polynomial]
  let sh := fun u : PTm n => Syn.shift u
  let z := gridPoint (var 0 : PTm (n+1))
  exact (power_product_evaluation (sh M) (sh D) (sh k) z hD hM lead hZero).eqTrans
    (pad_evaluation (binomial (succ (sh k))) (succ (sh D)) z).eqSymm

theorem padded_length (D k : PTm n) :
    Γ ⊢[PRAAx] length (leftPad (binomial (succ k)) (succ D)) ≐ succ (D+succ (succ k)) :=
  (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) (GaussianRationalPowerMinusOne.polynomial_length _)).eqTrans
    (by ipra_ring))

/-- At a place `j ≤ D + k + 2`, the recoded coefficients of `M·V` and of the padded binomial agree. -/
theorem exact_coefficient (M D k j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hM : Γ ⊢[PRAAx] length M ≐ succ D) (lead : Γ ⊢[PRAAx] entry M zero ≐ qone)
    (hZero : Γ ⊢[PRAAx] zeroRemainder M D k) (hj : Γ ⊢[PRAAx] le j (D+succ (succ k))) :
    Γ ⊢[PRAAx] recode (entry (product M (cofactor M D k) D (succ (succ k))) j) ≐
      recode (entry (leftPad (binomial (succ k)) (succ D)) j) :=
  coefficient_recode_equal _ _ _ j (product_length _ _ _ _) (padded_length D k)
    (exact_grid M D k hD hM lead hZero) hj

/-! ### The shape of the exact quotient -/

/-- **The first `D+1` coefficients of the exact quotient vanish.** -/
theorem exact_quotient_prefix (M D k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hM : Γ ⊢[PRAAx] length M ≐ succ D) (lead : Γ ⊢[PRAAx] entry M zero ≐ qone)
    (hZero : Γ ⊢[PRAAx] zeroRemainder M D k) (room : Γ ⊢[PRAAx] le (succ D) (succ (succ k))) :
    Γ ⊢[PRAAx] zeroPrefix (cofactor M D k) (succ D) := by
  let V := cofactor M D k
  let d : PTm n := succ (succ k)
  refine .orE (flag_cases V d) ?_ ?_
  · exact prefix_restrict V _ _ (all_zero_of_flag_zero V d Prf.hyp0)
      (le_trans room.wk (le_succ_self _))
  · let Δ := (flag V d ≐ one) :: Γ
    let j := first V d
    have hj : Δ ⊢[PRAAx] lt j (succ d) := found_of_flag_one V d Prf.hyp0
    have hJD : Δ ⊢[PRAAx] le j d := (succ_monus_succ _ _).eqSymm.eqTrans hj
    have zp : Δ ⊢[PRAAx] zeroPrefix V j := first_zero_prefix V d
    refine .orE (lt_or_le j (succ D)) ?_ ?_
    · have front : lt j (succ D) :: Δ ⊢[PRAAx] entry (product M V D d) j ≐ recode (entry V j) :=
        product_front M V D d j lead.wk.wk zp.wk hJD.wk
      have aligned : lt j (succ D) :: Δ ⊢[PRAAx]
          recode (entry (product M (cofactor M D k) D (succ (succ k))) j) ≐
            recode (entry (leftPad (binomial (succ k)) (succ D)) j) :=
        exact_coefficient M D k j hD.wk.wk hM.wk.wk lead.wk.wk hZero.wk.wk
          (le_trans hJD.wk (le_add_left _ _))
      have back : lt j (succ D) :: Δ ⊢[PRAAx] entry (leftPad (binomial (succ k)) (succ D)) j ≐ qzero :=
        pad_leading _ _ _ Prf.hyp0
      have bad := (recode_eq _ (recode_canonical _)).eqSymm.eqTrans
        ((recode_congr front.eqSymm).eqTrans (aligned.eqTrans ((recode_congr back).eqTrans recode_zero)))
      exact .botE _ ((first_nonzero V d hj.wk).impE bad)
    · exact prefix_restrict V _ _ zp.wk Prf.hyp0

/-- **The coefficient `V_(D+1)` of the exact quotient is one.** -/
theorem exact_quotient_lead (M D k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hM : Γ ⊢[PRAAx] length M ≐ succ D) (lead : Γ ⊢[PRAAx] entry M zero ≐ qone)
    (hZero : Γ ⊢[PRAAx] zeroRemainder M D k) (room : Γ ⊢[PRAAx] le (succ D) (succ (succ k))) :
    Γ ⊢[PRAAx] recode (entry (cofactor M D k) (succ D)) ≐ qone := by
  let V := cofactor M D k
  have zp := exact_quotient_prefix M D k hD hM lead hZero room
  have front := product_front M V D (succ (succ k)) (succ D) lead zp room
  have aligned := exact_coefficient M D k (succ D) hD hM lead hZero (le_trans room (le_add_left _ _))
  have back : Γ ⊢[PRAAx] entry (leftPad (binomial (succ k)) (succ D)) (succ D) ≐ qone :=
    (entry_congr (.eqRefl _) (add_zero _).eqSymm).eqTrans
      ((pad_tail _ _ _ (lt_congr (.eqRefl _)
        (GaussianRationalPowerMinusOne.polynomial_length _).eqSymm (zero_lt_succ _))).eqTrans (binomial_lead k))
  exact (recode_eq _ (recode_canonical _)).eqSymm.eqTrans
    ((recode_congr front.eqSymm).eqTrans (aligned.eqTrans ((recode_congr back).eqTrans
      (recode_eq _ qone_canonical))))

/-! ### Code equalities -/

theorem quotient_canonical (M D k : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (cofactor M D k) :=
  GaussianRationalMonicReduction.quotient_canonical _ _ _ _

/-- The entries of the exact quotient below `D+1` are the zero code. -/
theorem quotient_entry_zero (M D k i : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hM : Γ ⊢[PRAAx] length M ≐ succ D) (lead : Γ ⊢[PRAAx] entry M zero ≐ qone)
    (hZero : Γ ⊢[PRAAx] zeroRemainder M D k) (room : Γ ⊢[PRAAx] le (succ D) (succ (succ k)))
    (hi : Γ ⊢[PRAAx] lt i (succ D)) : Γ ⊢[PRAAx] entry (cofactor M D k) i ≐ qzero :=
  (recode_eq _ (canonical_coefficient_at _ _ (quotient_canonical M D k)
    (lt_congr (.eqRefl _) (cofactor_length M D k).eqSymm
      (le_trans hi (le_trans room (le_succ_self _)))))).eqSymm.eqTrans
    (zero_prefix_at _ _ _ (exact_quotient_prefix M D k hD hM lead hZero room) hi)

/-- The entry `D+1` of the exact quotient is the code one. -/
theorem quotient_entry_lead (M D k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hM : Γ ⊢[PRAAx] length M ≐ succ D) (lead : Γ ⊢[PRAAx] entry M zero ≐ qone)
    (hZero : Γ ⊢[PRAAx] zeroRemainder M D k) (room : Γ ⊢[PRAAx] le (succ D) (succ (succ k))) :
    Γ ⊢[PRAAx] entry (cofactor M D k) (succ D) ≐ qone :=
  (recode_eq _ (canonical_coefficient_at _ _ (quotient_canonical M D k)
    (lt_congr (.eqRefl _) (cofactor_length M D k).eqSymm
      ((succ_monus_succ _ _).eqTrans room)))).eqSymm.eqTrans
    (exact_quotient_lead M D k hD hM lead hZero room)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactQuotient
