import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDegree
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalBalance
import IPRADerivations.Core.BinderTactics

/-! # Uniqueness of the finite monic remainder at the original coefficients -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMonicRemainderUniqueness

open_ipra
open GaussianCoefficientL1 (subCoefficients sub_lookup subst_subCoefficients)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)
open GaussianRationalHorner (evaluate horner_canonical qzero qmul qadd canonical subst_evaluate subst_qadd subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (sub_length difference_evaluation)
open GaussianRationalPolynomialBuffers
  (leftPad pad_length pad_lookup pad_coefficient_before pad_evaluation pad_tail subst_leftPad)
open GaussianRationalPolynomialDegree
  (allZero flag_cases all_zero_of_flag_zero first first_zero_prefix first_nonzero found_of_flag_one)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalPolynomialProductDegree (product_all_zero_right product_entry_at)
open GaussianRationalSyntheticDivision
  (qone qmul_congr qsub_congr qone_canonical canonicalCoefficients subst_canonicalCoefficients canonical_coefficient_at)
open GaussianTranslatedNonconstant (recode recode_congr recode_canonical recode_eq zeroPrefix zero_prefix_at)
open GaussianRationalMonicReconstruction (recode_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "entry_congr" => Foundations.SequenceComposition.entry_congr
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

def sameDecomposition (F Q P R S : PTm n) : Fm PTm n := .all
  (qadd (qmul (evaluate (Syn.shift F) (var 0)) (evaluate (Syn.shift Q) (var 0))) (evaluate (Syn.shift R) (var 0)) ≐
    qadd (qmul (evaluate (Syn.shift F) (var 0)) (evaluate (Syn.shift P) (var 0))) (evaluate (Syn.shift S) (var 0)))

ipra_subst sameDecomposition [Syn.subst_shift, Syn.shift_subst]

theorem decomposition_at (F Q P R S z : PTm n) (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) : Γ ⊢[PRAAx]
    qadd (qmul (evaluate F z) (evaluate Q z)) (evaluate R z) ≐ qadd (qmul (evaluate F z) (evaluate P z)) (evaluate S z) := by
  simpa only [sameDecomposition, Fm.subst_eq, subst_qadd, subst_qmul, subst_evaluate,
    Syn.subst_inst_shift, Syn.inst_zero, Syn.subst_var] using h.allE z

private theorem balanced_difference (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a) (hd : Γ ⊢[PRAAx] canonical d)
    (h : Γ ⊢[PRAAx] qadd a b ≐ qadd c d) : Γ ⊢[PRAAx] qsub a c ≐ qsub d b :=
  (qsub_congr (GaussianReciprocalHorner.qsub_add_cancel a b ha).eqSymm (.eqRefl _)).eqTrans
    ((GaussianRationalBalance.lower_rearrangement (qadd a b) c b).eqSymm.eqTrans
      ((qsub_congr (qsub_congr h (.eqRefl _)) (.eqRefl _)).eqTrans
        (qsub_congr (GaussianRationalSyntheticDivision.qadd_sub_cancel c d hd) (.eqRefl _))))

private theorem difference_value (F Q P R S m d z : PTm n)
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

private theorem equal_difference_grid (F Q P R S m d : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] gridEqual (product F (subCoefficients Q P (succ d)) m d) (leftPad (subCoefficients S R m) (succ d)) (m+d) := by
  unfold gridEqual
  ipra_enter [hi] with [hF, hQ, hP, hR, hS, h]
    using [subst_length, subst_product, subst_subCoefficients, subst_leftPad, subst_sameDecomposition]
  let sh := fun t : PTm n => Syn.shift t
  exact difference_value (sh F) (sh Q) (sh P) (sh R) (sh S) (sh m) (sh d) (gridPoint (var 0)) hF hQ hP hR hS h

private theorem quotient_difference_zero (F V W m d : PTm n)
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

/-- Two exact decompositions by the same monic polynomial have identical
remainder coefficients whenever both remainder lists have length m. -/
theorem remainder_coefficients_unique (F Q P R S m d : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (cR : Γ ⊢[PRAAx] canonicalCoefficients R) (cS : Γ ⊢[PRAAx] canonicalCoefficients S)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ entry (Syn.shift R) (var 0) ≐ entry (Syn.shift S) (var 0)) := by
  let V := subCoefficients Q P (succ d)
  let W := subCoefficients S R m
  let A := product F V m d
  let B := leftPad W (succ d)
  have grid : Γ ⊢[PRAAx] gridEqual A B (m+d) := equal_difference_grid F Q P R S m d hF hQ hP hR hS h
  have zV := quotient_difference_zero F V W m d lead (sub_length S R m) grid
  have zA : Γ ⊢[PRAAx] allZero A (m+d) := product_all_zero_right F V m d zV
  have hA : Γ ⊢[PRAAx] length A ≐ succ (m+d) := product_length F V m d
  have hB : Γ ⊢[PRAAx] length B ≐ succ (m+d) :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) (sub_length S R m)).eqTrans (by ipra_ring))
  ipra_enter [hi] with [grid, zA, hA, hB, hR, hS, cR, cS]
    using [subst_entry, subst_length, subst_canonicalCoefficients, GaussianRationalGridCoefficientEquality.subst_gridEqual,
      GaussianRationalPolynomialDegree.subst_allZero]
  let sh := fun t : PTm n => Syn.shift t
  let i : PTm (n+1) := var 0
  let j := succ (sh d)+i
  let Δ := lt i (sh m) :: Γ.map Fm.shift
  have here : Δ ⊢[PRAAx] le (succ i) (sh m) := by
    simpa only [Δ, i, sh, Syn.shift, lt] using hi
  have bound : Δ ⊢[PRAAx] lt j (succ (sh m+sh d)) :=
    le_congr (by unfold j; ipra_ring) (by ipra_ring) (add_le_add_left (succ (sh d)) here)
  have same := coefficient_recode_equal (sh A) (sh B) (sh m+sh d) j hA hB grid
    ((succ_monus_succ _ _).eqSymm.eqTrans bound)
  have lookup : Δ ⊢[PRAAx] entry (sh B) j ≐ qsub (entry (sh S) i) (entry (sh R) i) := by
    have read := (pad_tail (subCoefficients (sh S) (sh R) (sh m)) (succ (sh d)) i
      (lt_congr (.eqRefl _) (sub_length _ _ _).eqSymm hi)).eqTrans (sub_lookup (sh S) (sh R) (sh m) i hi)
    simpa only [B, W, Δ, sh, j, i, Syn.shift, subst_leftPad, subst_subCoefficients, PTm.subst_succ] using read
  have zeroDiff := (recode_eq _ (GaussianRationalMetric.qsub_canonical _ _)).eqSymm.eqTrans
    ((recode_congr lookup.eqSymm).eqTrans (same.eqSymm.eqTrans (zero_prefix_at _ _ _ zA bound)))
  have eq := (GaussianRationalValueEquality.recode_eq_iff_difference_zero _ _).iffMpr zeroDiff
  exact ((recode_eq _ (canonical_coefficient_at _ _ cR (lt_congr (.eqRefl _) hR.eqSymm hi))).eqSymm.eqTrans
    (eq.eqSymm.eqTrans (recode_eq _ (canonical_coefficient_at _ _ cS (lt_congr (.eqRefl _) hS.eqSymm hi)))))

/-- A common leading pad removes any need to compute the quotient degrees
or to trim the original outputs before comparing two remainders. -/
theorem remainder_coefficients_unique_lengths (F Q P R S m d e : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ e)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (cR : Γ ⊢[PRAAx] canonicalCoefficients R) (cS : Γ ⊢[PRAAx] canonicalCoefficients S)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ entry (Syn.shift R) (var 0) ≐ entry (Syn.shift S) (var 0)) := by
  let Q₁ := leftPad Q (succ e)
  let P₁ := leftPad P (succ d)
  let L := succ (d+e)
  have qLen : Γ ⊢[PRAAx] length Q₁ ≐ succ L :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) hQ).eqTrans (by unfold L; ipra_ring))
  have pLen : Γ ⊢[PRAAx] length P₁ ≐ succ L :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) hP).eqTrans (by unfold L; ipra_ring))
  apply remainder_coefficients_unique F Q₁ P₁ R S m L hF lead qLen pLen hR hS cR cS
  unfold sameDecomposition
  ipra_enter with [h] using [Q₁, P₁, subst_leftPad, subst_sameDecomposition]
  let sh := fun t : PTm n => Syn.shift t
  let z : PTm (n+1) := var 0
  exact (GaussianRationalSyntheticDivision.qadd_congr (qmul_congr (.eqRefl _) (pad_evaluation _ _ _)) (.eqRefl _)).eqTrans
    ((decomposition_at (sh F) (sh Q) (sh P) (sh R) (sh S) z h).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr
        (qmul_congr (.eqRefl _) (pad_evaluation _ _ _).eqSymm) (.eqRefl _)))

end LeanProofs.IPRA.Analysis.GaussianRationalMonicRemainderUniqueness
