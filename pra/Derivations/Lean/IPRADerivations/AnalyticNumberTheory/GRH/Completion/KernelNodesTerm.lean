import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapTruncation

/-!
# One summand of a recentred coefficient at one node

Notation as in `WideCapTruncation`: the chart weight of the coefficient of degree `j+l` in the
recentred coefficient of degree `j` is `P(j+l,j) = C(j+l,j) 4^l / 8^(j+l)`
(`radiusPoint (chartNumerator (j+l) j) (8^(j+l))`), and the Taylor coefficient of the exponential
at the argument `a` is `a^e / e!` (`GaussianScalarExponentialDiagonal.coefficient a e`). Write
`a/2` for `halfPoint a`.

Proved here, as an object derivation for free terms (no hypothesis):

* `term_identity`: for every Gaussian rational `a` and all `j, l`,

    `(a^(j+l) / (j+l)!) · C(j+l,j) 4^l / 8^(j+l) = (1/8^j) · (a^j / j!) · ((a/2)^l / l!)`.

The scalar part is `C(j+l,j) · j! l! = (j+l)!` (`Combinatorics.BinomialIdentities.binom_eq`) and
`8^(j+l) = 8^j 2^l 4^l`; the powers of `a` split as `a^(j+l) = a^j a^l` and
`(a/2)^l = a^l / 2^l`.

Not proved here: nothing is assumed; the module has no hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesTerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_multiply radius_power
  radius_represents subst_radiusPoint)
open GaussianRationalHorner (qmul subst_qmul canonical_unique represents_congr positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (power_add power_product qmul_shuffle swap_last)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianScalarExponentialDiagonal (coefficient)
open WideCapTruncation (chartNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Halving -/

/-- `a/2`. -/
def halfPoint (a : PTm n) : PTm n := qmul (radiusPoint one two) a
ipra_subst halfPoint [subst_qmul,subst_radiusPoint]

theorem inverse_factorial_radius (e : PTm n) : inverseFactorial e = radiusPoint one (fact e) := rfl

/-- `(a/2)^l = a^l / 2^l`. -/
theorem half_power (a l : PTm n) :
    Γ ⊢[PRAAx] power (halfPoint a) l ≐ qmul (radiusPoint one (pw two l)) (power a l) :=
  (power_product _ _ l).eqTrans (qmul_congr ((radius_power one two l Common.one_le_two).eqTrans
    (radius_congr (Order.pw_one_base l) (.eqRefl _))) (.eqRefl _))

/-! ### The scalar identity -/

/-- `C(j+l,j) ≥ 1`. -/
theorem binom_positive (j l : PTm n) : Γ ⊢[PRAAx] le one (binom (j+l) j) :=
  .orE (zero_or_succ (binom (j+l) j))
    (lt_irrefl zero _ (lt_congr (.eqRefl _) ((binom_eq (le_add_right j l)).eqTrans (mul_eq_zero_of_right Prf.hyp0))
      (factorial_positive (Γ := Γ) (j+l)).wk))
    (le_of_eq_add (d := pred (binom (j+l) j)) (Prf.hyp0.eqTrans (by ipra_ring)))

/-- The numerator `C(j+l,j) 4^l`. -/
theorem numerator_read (j l : PTm n) :
    Γ ⊢[PRAAx] chartNumerator (j+l) j ≐ binom (j+l) j*pw (num 4) l := by
  unfold chartNumerator
  have g : Γ ⊢[PRAAx] gb (j+l) j ≐ binom (j+l) j :=
    (congrMul (LeanProofs.IPRA.Combinatorics.Stirling.gle_of_le (le_add_right j l)) (.eqRefl _)).eqTrans
      (one_mul _)
  exact congrMul g (congrAp2 powF (add_monus' l j) (.eqRefl _))

/-- `(j+l)! 8^(j+l) = (8^j (j! (l! 2^l))) · C(j+l,j) 4^l`. -/
theorem denominator_split (j l : PTm n) :
    Γ ⊢[PRAAx] fact (j+l)*pw (num 8) (j+l) ≐
      (pw (num 8) j*(fact j*(fact l*pw two l)))*chartNumerator (j+l) j := by
  have hf : Γ ⊢[PRAAx] fact (j+l) ≐ fact j*fact l*binom (j+l) j :=
    (binom_eq (Γ := Γ) (k := j) (n := j+l) (le_add_right j l)).eqTrans
      (congrMul (congrMul (.eqRefl _) (congrAp2 factF (add_monus' l j) (.eqRefl _))) (.eqRefl _))
  have h8 : Γ ⊢[PRAAx] pw (num 8) (j+l) ≐ pw (num 8) j*(pw two l*pw (num 4) l) := by ipra_pow_eq
  ipra_rw [hf, h8, numerator_read j l]
  ipra_ring

/-- `radiusPoint (A c) (B c) = radiusPoint A B` for `B, c ≥ 1`. -/
theorem radius_rescale (A B c : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] radiusPoint (A*c) (B*c) ≐ radiusPoint A B := by
  have hD := positive_product (Γ := Γ) B c hB hc
  refine canonical_unique _ _ _ _ (GaussianRationalHorner.ofGaussian_canonical _ _ hD)
    (GaussianRationalHorner.ofGaussian_canonical _ _ hB) hD (radius_represents (A*c) (B*c) hD)
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) (GaussianRationalHorner.represents_rescale _ _ B c
      (radius_represents A B hB)))
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [radiusNumerator,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,
    ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
  all_goals ipra_simps
  all_goals ring

/-- `(1/(j+l)!) · C(j+l,j) 4^l/8^(j+l) = (1/8^j) (1/j!) (1/l!) (1/2^l)`. -/
theorem scalar_identity (j l : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint one (fact (j+l))) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐
      qmul (radiusPoint one (pw (num 8) j))
        (qmul (radiusPoint one (fact j)) (qmul (radiusPoint one (fact l)) (radiusPoint one (pw two l)))) := by
  have p8j : Γ ⊢[PRAAx] le one (pw (num 8) j) := by ipra_pow_le
  have p2 : Γ ⊢[PRAAx] le one (pw two l) := by ipra_pow_le
  have dl := positive_product _ _ (factorial_positive (Γ := Γ) l) p2
  have dj := positive_product _ _ (factorial_positive (Γ := Γ) j) dl
  have hc : Γ ⊢[PRAAx] le one (chartNumerator (j+l) j) :=
    le_congr (.eqRefl _) (numerator_read j l).eqSymm
      (positive_product _ _ (binom_positive j l) (by ipra_pow_le : Γ ⊢[PRAAx] le one (pw (num 4) l)))
  exact ((radius_multiply _ _ _ _ (factorial_positive (j+l)) (by ipra_pow_le)).eqTrans
      ((radius_congr (one_mul _) (denominator_split j l)).eqTrans
        ((radius_congr (one_mul _).eqSymm (.eqRefl _)).eqTrans
          (radius_rescale one _ _ (positive_product _ _ p8j dj) hc)))).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) ((radius_multiply _ _ _ _ (factorial_positive l) p2).eqTrans
        (radius_congr (one_mul one) (.eqRefl _))))).eqTrans
      ((qmul_congr (.eqRefl _) ((radius_multiply _ _ _ _ (factorial_positive j) dl).eqTrans
          (radius_congr (one_mul one) (.eqRefl _)))).eqTrans
        ((radius_multiply _ _ _ _ p8j dj).eqTrans (radius_congr (one_mul one) (.eqRefl _))))).eqSymm

/-! ### The summand -/

/-- `(a^(j+l)/(j+l)!) · P(j+l,j) = (1/8^j) · (a^j/j!) · ((a/2)^l/l!)`. -/
theorem term_identity (a j l : PTm n) :
    Γ ⊢[PRAAx] qmul (coefficient a (j+l)) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐
      qmul (radiusPoint one (pw (num 8) j)) (qmul (coefficient a j) (coefficient (halfPoint a) l)) :=
  ((qmul_congr (qmul_congr (.eqRefl _) (power_add a j l)) (.eqRefl _)).eqTrans
    ((swap_last _ _ _).eqTrans (qmul_congr (scalar_identity j l) (.eqRefl _)))).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _)
        ((qmul_congr (.eqRefl _) (half_power a l)).eqTrans (qmul_associative _ _ _).eqSymm))).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_shuffle _ _ _ _)).eqTrans (qmul_associative _ _ _).eqSymm)).eqSymm

#print axioms term_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesTerm
