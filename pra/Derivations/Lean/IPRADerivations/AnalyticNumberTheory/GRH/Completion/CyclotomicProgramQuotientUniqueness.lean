import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness
import IPRADerivations.Core.BinderTactics

/-!
# Uniqueness of the quotient coefficients of a monic division

Notation: `F` is a Gaussian coefficient list of length `m+1` with leading coefficient one (a monic
polynomial of degree `m`); `Q`, `P` are Gaussian lists of length `d+1`, `R`, `S` lists of length
`m`. `sameDecomposition F Q P R S` says `F(z)·Q(z) + R(z) = F(z)·P(z) + S(z)` at every point `z`.

`GaussianRationalMonicRemainderUniqueness.remainder_coefficients_unique` derives from this that the
coefficients of `R` and `S` agree. Its proof shows on the way that the coefficients of `Q − P`
vanish, but that step is private. This module repeats the step and proves:

* `quotient_entry_unique`: if moreover the coefficients of `Q` and `P` are canonical codes, then
  `Q_i = P_i` for every `i ≤ d` (equality of codes).

The argument is the one of the source module: `F·(Q − P) = S − R` at the grid points, the product
of a monic `F` with a nonzero list has a nonzero coefficient of index at most `d`, while the padded
list `S − R` vanishes there.

Nothing is assumed beyond the displayed lengths, the monic leading coefficient, canonicity and the
decomposition.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramQuotientUniqueness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientL1 (subCoefficients sub_lookup subst_subCoefficients)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)
open GaussianRationalHorner (evaluate horner_canonical qzero qmul qadd canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (sub_length difference_evaluation)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_lookup pad_coefficient_before
  pad_evaluation subst_leftPad)
open GaussianRationalPolynomialDegree (allZero flag_cases all_zero_of_flag_zero first
  first_zero_prefix first_nonzero found_of_flag_one)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalPolynomialProductDegree (product_entry_at)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qone_canonical
  canonicalCoefficients canonical_coefficient_at)
open GaussianTranslatedNonconstant (recode recode_congr recode_canonical recode_eq zeroPrefix
  zero_prefix_at)
open GaussianRationalMonicReconstruction (recode_zero)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition decomposition_at
  subst_sameDecomposition)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The difference of two decompositions -/

theorem balanced_difference (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a) (hd : Γ ⊢[PRAAx] canonical d)
    (h : Γ ⊢[PRAAx] qadd a b ≐ qadd c d) : Γ ⊢[PRAAx] qsub a c ≐ qsub d b :=
  (qsub_congr (GaussianReciprocalHorner.qsub_add_cancel a b ha).eqSymm (.eqRefl _)).eqTrans
    ((GaussianRationalBalance.lower_rearrangement (qadd a b) c b).eqSymm.eqTrans
      ((qsub_congr (qsub_congr h (.eqRefl _)) (.eqRefl _)).eqTrans
        (qsub_congr (GaussianRationalSyntheticDivision.qadd_sub_cancel c d hd) (.eqRefl _))))

theorem difference_value (F Q P R S m d z : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] evaluate (product F (subCoefficients Q P (succ d)) m d) z ≐
      evaluate (leftPad (subCoefficients S R m) (succ d)) z := by
  let V := subCoefficients Q P (succ d)
  let W := subCoefficients S R m
  have eval := product_evaluation F V m d z hF (sub_length Q P (succ d))
  exact eval.eqTrans ((qmul_congr (.eqRefl _) (difference_evaluation Q P (succ d) z hQ hP)).eqTrans
    ((GaussianRationalRoundedPower.multiplication_difference _ _ _).eqSymm.eqTrans
      ((balanced_difference _ _ _ _ (GaussianRationalHorner.qmul_canonical _ _) (horner_canonical _ _ _)
        (decomposition_at F Q P R S z h)).eqTrans
          ((pad_evaluation W (succ d) z).eqTrans (difference_evaluation S R m z hS hR)).eqSymm)))

theorem equal_difference_grid (F Q P R S m d : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] gridEqual (product F (subCoefficients Q P (succ d)) m d)
      (leftPad (subCoefficients S R m) (succ d)) (m+d) := by
  unfold gridEqual
  ipra_enter [hi] with [hF, hQ, hP, hR, hS, h]
    using [subst_length, subst_product, subst_subCoefficients, subst_leftPad, subst_sameDecomposition]
  let sh := fun t : PTm n => Syn.shift t
  exact difference_value (sh F) (sh Q) (sh P) (sh R) (sh S) (sh m) (sh d) (gridPoint (var 0))
    hF hQ hP hR hS h

/-- The difference of the two quotients has only zero coefficients. -/
theorem quotient_difference_zero (F V W m d : PTm n)
    (hF : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hW : Γ ⊢[PRAAx] length W ≐ m)
    (grid : Γ ⊢[PRAAx] gridEqual (product F V m d) (leftPad W (succ d)) (m+d)) :
    Γ ⊢[PRAAx] allZero V d := by
  refine .orE (flag_cases V d) (all_zero_of_flag_zero V d Prf.hyp0) ?_
  let Δ := (GaussianRationalPolynomialDegree.flag V d ≐ one) :: Γ
  let A := product F V m d
  let B := leftPad W (succ d)
  let j := first V d
  have hj : Δ ⊢[PRAAx] lt j (succ d) := found_of_flag_one V d Prf.hyp0
  have hJD : Δ ⊢[PRAAx] le j d := (succ_monus_succ _ _).eqSymm.eqTrans hj
  have jN : Δ ⊢[PRAAx] le j (m+d) := le_trans hJD (le_add_left _ _)
  have vacuous : Δ ⊢[PRAAx] zeroPrefix F zero := by
    unfold zeroPrefix
    refine .allI (.impI ?_)
    simp only [Syn.shift, PTm.subst_zero]
    exact lt_zero_absurd _ Prf.hyp0
  have a := (entry_congr (.eqRefl A) (zero_add j).eqSymm).eqTrans
    (product_entry_at F V m d zero j vacuous (first_zero_prefix V d) (zero_le _) hJD)
  have front : Δ ⊢[PRAAx] entry A j ≐ recode (entry V j) :=
    a.eqTrans ((qmul_congr ((recode_congr hF.wk).eqTrans (recode_eq _ qone_canonical)) (.eqRefl _)).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (recode_canonical _))))
  have back : Δ ⊢[PRAAx] entry B j ≐ qzero :=
    (pad_lookup W (succ d) j (le_trans hj (le_add_right _ _))).eqTrans (pad_coefficient_before _ _ _ hj)
  have len : Δ ⊢[PRAAx] length B ≐ succ (m+d) :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) hW.wk).eqTrans (by ipra_ring))
  have aligned := coefficient_recode_equal A B (m+d) j (product_length F V m d) len grid.wk jN
  have bad := (recode_eq _ (recode_canonical _)).eqSymm.eqTrans
    ((recode_congr front.eqSymm).eqTrans (aligned.eqTrans ((recode_congr back).eqTrans recode_zero)))
  exact .botE _ ((first_nonzero V d hj).impE bad)

/-! ### Uniqueness of the quotient -/

/-- **Uniqueness of the quotient coefficients.** Two decompositions `F·Q + R = F·P + S` by the same
monic `F`, with remainders of length `m` and canonical quotients of the same length `d+1`, have
equal quotient coefficients. -/
theorem quotient_entry_unique (F Q P R S m d i : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (cQ : Γ ⊢[PRAAx] canonicalCoefficients Q) (cP : Γ ⊢[PRAAx] canonicalCoefficients P)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] entry Q i ≐ entry P i := by
  let V := subCoefficients Q P (succ d)
  let W := subCoefficients S R m
  have grid := equal_difference_grid F Q P R S m d hF hQ hP hR hS h
  have zV : Γ ⊢[PRAAx] allZero V d := quotient_difference_zero F V W m d lead (sub_length S R m) grid
  have z : Γ ⊢[PRAAx] recode (entry V i) ≐ qzero := zero_prefix_at V (succ d) i zV hi
  have diff : Γ ⊢[PRAAx] qsub (entry Q i) (entry P i) ≐ qzero :=
    (recode_eq _ (GaussianRationalMetric.qsub_canonical _ _)).eqSymm.eqTrans
      ((recode_congr (sub_lookup Q P (succ d) i hi).eqSymm).eqTrans z)
  have same := (GaussianRationalValueEquality.recode_eq_iff_difference_zero _ _).iffMpr diff
  exact (recode_eq _ (canonical_coefficient_at _ _ cQ (lt_congr (.eqRefl _) hQ.eqSymm hi))).eqSymm.eqTrans
    (same.eqTrans (recode_eq _ (canonical_coefficient_at _ _ cP (lt_congr (.eqRefl _) hP.eqSymm hi))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramQuotientUniqueness
