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
theorem binom_positive (j l : PTm n) : Γ ⊢[PRAAx] le one (binom (j+l) j) := by
  have hf := binom_eq (Γ := Γ) (k := j) (n := j+l) (le_add_right j l)
  have pos := factorial_positive (Γ := Γ) (j+l)
  refine .orE (zero_or_succ (binom (j+l) j)) ?_ ?_
  · have z : ((binom (j+l) j ≐ zero) :: Γ) ⊢[PRAAx] fact (j+l) ≐ zero :=
      hf.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0)
    have bad : ((binom (j+l) j ≐ zero) :: Γ) ⊢[PRAAx] le one zero := le_congr (.eqRefl _) z pos.wk
    have e := eq_add_of_le bad
    exact succ_ne_zero' _ ((by ipra_ring : ((binom (j+l) j ≐ zero) :: Γ) ⊢[PRAAx]
      succ (monus zero one) ≐ one+monus zero one).eqTrans e.eqSymm)
  · exact le_of_eq_add (d := pred (binom (j+l) j)) (Prf.hyp0.eqTrans (by ipra_ring))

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
  have h8 : Γ ⊢[PRAAx] pw (num 8) (j+l) ≐ pw (num 8) j*(pw two l*pw (num 4) l) :=
    (pw_add (num 8) j l).eqTrans (congrMul (.eqRefl _)
      ((congrAp2 powF (.eqRefl l) (by ipra_ring : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ two*num 4)).eqTrans
        (pw_mul_bases two (num 4) l)))
  exact (congrMul hf h8).eqTrans ((by ipra_ring : Γ ⊢[PRAAx]
      fact j*fact l*binom (j+l) j*(pw (num 8) j*(pw two l*pw (num 4) l)) ≐
        (pw (num 8) j*(fact j*(fact l*pw two l)))*(binom (j+l) j*pw (num 4) l)).eqTrans
    (congrMul (.eqRefl _) (numerator_read j l).eqSymm))

/-- `radiusPoint (A c) (B c) = radiusPoint A B` for `B, c ≥ 1`. -/
theorem radius_rescale (A B c : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] radiusPoint (A*c) (B*c) ≐ radiusPoint A B := by
  have hD := positive_product (Γ := Γ) B c hB hc
  have right := GaussianRationalHorner.represents_rescale (radiusPoint A B) (radiusNumerator A) B c
    (radius_represents A B hB)
  apply canonical_unique _ _ _ _ (GaussianRationalHorner.ofGaussian_canonical _ _ hD)
    (GaussianRationalHorner.ofGaussian_canonical _ _ hB) hD (radius_represents (A*c) (B*c) hD)
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) right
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
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)
  have p8 : ∀ e : PTm n, Γ ⊢[PRAAx] le one (pw (num 8) e) :=
    fun e => GaussianPolynomialPerturbation.power_positive (num 8) e h8
  have p2 : Γ ⊢[PRAAx] le one (pw two l) := GaussianPolynomialPerturbation.power_positive two l Common.one_le_two
  have fj := factorial_positive (Γ := Γ) j
  have fl := factorial_positive (Γ := Γ) l
  have fjl := factorial_positive (Γ := Γ) (j+l)
  have dl := positive_product _ _ fl p2
  have dj := positive_product _ _ fj dl
  have dB := positive_product _ _ (p8 j) dj
  have hc : Γ ⊢[PRAAx] le one (chartNumerator (j+l) j) :=
    le_congr (.eqRefl _) (numerator_read j l).eqSymm
      (positive_product _ _ (binom_positive j l)
        (GaussianPolynomialPerturbation.power_positive (num 4) l (le_of_eq_add (d := num 3) (by ipra_ring))))
  have left : Γ ⊢[PRAAx] qmul (radiusPoint one (fact (j+l))) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐
      radiusPoint one (pw (num 8) j*(fact j*(fact l*pw two l))) :=
    (radius_multiply _ _ _ _ fjl (p8 (j+l))).eqTrans ((radius_congr (one_mul _) (denominator_split j l)).eqTrans
      ((radius_congr (one_mul _).eqSymm (.eqRefl _)).eqTrans (radius_rescale one _ _ dB hc)))
  have right : Γ ⊢[PRAAx] qmul (radiusPoint one (pw (num 8) j))
        (qmul (radiusPoint one (fact j)) (qmul (radiusPoint one (fact l)) (radiusPoint one (pw two l)))) ≐
      radiusPoint one (pw (num 8) j*(fact j*(fact l*pw two l))) :=
    (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) ((radius_multiply _ _ _ _ fl p2).eqTrans
      (radius_congr (one_mul one) (.eqRefl _))))).eqTrans
    ((qmul_congr (.eqRefl _) ((radius_multiply _ _ _ _ fj dl).eqTrans (radius_congr (one_mul one) (.eqRefl _)))).eqTrans
      ((radius_multiply _ _ _ _ (p8 j) dj).eqTrans (radius_congr (one_mul one) (.eqRefl _))))
  exact left.eqTrans right.eqSymm

/-! ### The summand -/

/-- `(a^(j+l)/(j+l)!) · P(j+l,j) = (1/8^j) · (a^j/j!) · ((a/2)^l/l!)`. -/
theorem term_identity (a j l : PTm n) :
    Γ ⊢[PRAAx] qmul (coefficient a (j+l)) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐
      qmul (radiusPoint one (pw (num 8) j)) (qmul (coefficient a j) (coefficient (halfPoint a) l)) := by
  let X := power a j
  let Y := power a l
  let P := radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))
  let R := radiusPoint one (pw (num 8) j)
  let Fj := radiusPoint one (fact j)
  let Fl := radiusPoint one (fact l)
  let H := radiusPoint one (pw two l)
  have left : Γ ⊢[PRAAx] qmul (coefficient a (j+l)) P ≐ qmul (qmul R (qmul Fj (qmul Fl H))) (qmul X Y) := by
    show Γ ⊢[PRAAx] qmul (qmul (radiusPoint one (fact (j+l))) (power a (j+l))) P ≐ _
    exact (qmul_congr (qmul_congr (.eqRefl _) (power_add a j l)) (.eqRefl P)).eqTrans
      ((swap_last _ _ _).eqTrans (qmul_congr (scalar_identity j l) (.eqRefl _)))
  have right : Γ ⊢[PRAAx] qmul R (qmul (coefficient a j) (coefficient (halfPoint a) l)) ≐
      qmul (qmul R (qmul Fj (qmul Fl H))) (qmul X Y) := by
    show Γ ⊢[PRAAx] qmul R (qmul (qmul Fj X) (qmul Fl (power (halfPoint a) l))) ≐ _
    exact (qmul_congr (.eqRefl R) (qmul_congr (.eqRefl _)
        ((qmul_congr (.eqRefl Fl) (half_power a l)).eqTrans (qmul_associative Fl H Y).eqSymm))).eqTrans
      ((qmul_congr (.eqRefl R) (qmul_shuffle Fj X (qmul Fl H) Y)).eqTrans
        (qmul_associative R (qmul Fj (qmul Fl H)) (qmul X Y)).eqSymm)
  exact left.eqTrans right.eqSymm

#print axioms term_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesTerm
