import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleJetGeometric
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocalZero
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialLowJetProduct

/-!
# The low coefficients of a pole germ do not depend on its degree

`ModelGermPole.poleGerm r c d` is `reciprocalTable (poleFactor r c) one d u` with
`u = reciprocal (c − r)`: the table `u·Σ_{m ≤ d} X^m`, `X = 1 − ((c − r) + w)·u` (the defect table
of the linear table `poleFactor r c`). `jetEqual P N Q M H`
(`Analysis.GaussianPolynomialLowJetProduct`): the tables `P`, `Q` of the degrees `N`, `M` have the
same coefficients of the exponents `0, …, H`.

## Results (arbitrary terms, arbitrary context; no hypothesis on `r`, `c`)

* `defect_constant`: the constant coefficient of the defect table of a linear table `V` is
  `1 − r₀·V_1`;
* `reciprocal_table_entry_low`, `reciprocal_table_jet`: **if `r₀·(1 − r₀·V_1) = 0`, the
  coefficients of the exponents `e ≤ J` of `reciprocalTable V one d r₀` are those of
  `reciprocalTable V one J r₀`, for `J ≤ d`** (`PoleJetGeometric.scaled_table_low`);
* `pole_factor_constant`: the constant coefficient of `poleFactor r c` is `c − r`;
* `pole_annihilated`: `u·(1 − u·(c − r)) = 0` for `u = reciprocal (c − r)`
  (`GaussianRationalReciprocalZero.reciprocal_defect_zero`: both for `c − r` of a nonzero norm,
  where `1 − u·(c − r) = 0`, and for `c − r` of the norm zero, where `u = 0`);
* `pole_germ_entry_low`, **`pole_germ_jet`: `jetEqual (poleGerm r c d) d (poleGerm r c K) K K` for
  `K ≤ d`**: the hypotheses `jb`, `j0` of `FootLowerPolar.polar_chart_low`.

## What is not claimed

The identity is for the scaled table. The unscaled sum `Σ_{m ≤ d} X^m` has the constant coefficient
`Σ_{m ≤ d} (1 − u·(c − r))^m`, which is `1` for `c − r` of a nonzero norm and `d + 1` for the norm
zero; in the second case the germ is the zero table because `u = 0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetGerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialLowJetProduct (jetEqual)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qzero_add)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalCoefficientScaling (scaled_lookup)
open GaussianRationalPolynomialBuffers (added_lookup pad_tail append_lookup leftPad appendZero)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalLinearProduct (padded_outside)
open PrimeWindowTowerModelGeometric (table table_length)
open PrimeWindowTowerModelReciprocal (defect reciprocalTable subst_reciprocalTable)
open ModelGermPole (poleFactor poleGerm subst_poleGerm pole_factor_length)
open PoleJetGeometric (scaled_table_low)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Two entries of padded singletons -/

/-- The entry of the index one of a singleton padded on the left by one zero. -/
theorem pad_singleton_one (a : PTm n) : Γ ⊢[PRAAx] entry (leftPad (singleton a) one) one ≐ a :=
  (entry_congr (.eqRefl _) (add_zero one).eqSymm).eqTrans
    ((pad_tail (singleton a) one zero
      (lt_congr (.eqRefl _) (singleton_length a).eqSymm
        (Common.lt_succ_of_le (le_refl zero)))).eqTrans (singleton_lookup a))

/-- The entry of the index one of a singleton with one zero appended. -/
theorem append_singleton_one (a : PTm n) :
    Γ ⊢[PRAAx] entry (appendZero (singleton a)) one ≐ qzero :=
  (append_lookup (singleton a) one
      (le_congr (.eqRefl one) (singleton_length a).eqSymm (le_refl one))).eqTrans
    (padded_outside (singleton a) _ one
      (le_congr (singleton_length a).eqSymm (.eqRefl one) (le_refl one)))

/-! ### The reciprocal table of a linear table -/

/-- The constant coefficient of the defect table of a linear table: `1 − r₀·V_1`. -/
theorem defect_constant (V r₀ : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ one) :
    Γ ⊢[PRAAx] entry (defect V one r₀) one ≐ qadd qone (qmul (qnegative r₀) (entry V one)) :=
  (added_lookup _ _ (succ one) one (Common.lt_succ_of_le (le_refl one))).eqTrans
    (qadd_congr (pad_singleton_one qone)
      (scaled_lookup V (qnegative r₀) one
        (lt_congr (.eqRefl _) hV.eqSymm (Common.lt_succ_of_le (le_refl one)))))

/-- **The coefficient of the exponent `e ≤ J` of the reciprocal table of a linear table does not
depend on the degree `d ≥ J`**, if `r₀·(1 − r₀·V_1) = 0`. -/
theorem reciprocal_table_entry_low (V r₀ d J e : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ one)
    (h0 : Γ ⊢[PRAAx] qmul r₀ (qadd qone (qmul (qnegative r₀) (entry V one))) ≐ qzero)
    (hJ : Γ ⊢[PRAAx] le J d) (he : Γ ⊢[PRAAx] le e J) :
    Γ ⊢[PRAAx] entry (reciprocalTable V one d r₀) (monus d e) ≐
      entry (reciprocalTable V one J r₀) (monus J e) := by
  have hu : Γ ⊢[PRAAx] qmul r₀ (entry (defect V one r₀) one) ≐ qzero :=
    (qmul_congr (.eqRefl r₀) (defect_constant V r₀ hV)).eqTrans h0
  have lookup : ∀ D x : PTm n, Γ ⊢[PRAAx] entry (reciprocalTable V one D r₀) (monus D x) ≐
      qmul r₀ (entry (table (defect V one r₀) one D) (monus D x)) := fun D x =>
    scaled_lookup _ r₀ _ (lt_congr (.eqRefl _)
      ((table_length (defect V one r₀) one D).eqTrans
        (congrSucc (Common.mul_one_right D))).eqSymm
      (Common.lt_succ_of_le (Common.monus_le_self D x)))
  exact (lookup d e).eqTrans
    ((scaled_table_low r₀ _ d J e hu hJ he).eqTrans (lookup J e).eqSymm)

/-- **The reciprocal tables of a linear table of the degrees `d` and `J ≤ d` have the same jet of
the order `J`**, if `r₀·(1 − r₀·V_1) = 0`. -/
theorem reciprocal_table_jet (V r₀ d J : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ one)
    (h0 : Γ ⊢[PRAAx] qmul r₀ (qadd qone (qmul (qnegative r₀) (entry V one))) ≐ qzero)
    (hJ : Γ ⊢[PRAAx] le J d) :
    Γ ⊢[PRAAx] jetEqual (reciprocalTable V one d r₀) d (reciprocalTable V one J r₀) J J := by
  unfold jetEqual
  ipra_enter [he0] with [hV, h0, hJ] using [subst_reciprocalTable, subst_length]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he hJ)).eqTrans
    ((reciprocal_table_entry_low _ _ _ _ (var 0) hV h0 hJ he).eqTrans
      (exponent_inside _ _ _ he).eqSymm)

/-! ### The pole germ -/

/-- The constant coefficient of the factor `w + (c − r)`. -/
theorem pole_factor_constant (r c : PTm n) :
    Γ ⊢[PRAAx] entry (poleFactor r c) one ≐ qsub c r :=
  (added_lookup _ _ two one (Common.lt_succ_of_le (le_refl one))).eqTrans
    ((qadd_congr (append_singleton_one _) (pad_singleton_one _)).eqTrans
      (qzero_add _ (qsub_canonical c r)))

/-- `u·(1 − u·(c − r)) = 0` for `u = reciprocal (c − r)`, with no hypothesis on `c − r`. -/
theorem pole_annihilated (r c : PTm n) :
    Γ ⊢[PRAAx] qmul (reciprocal (qsub c r))
      (qadd qone (qmul (qnegative (reciprocal (qsub c r))) (entry (poleFactor r c) one))) ≐
        qzero :=
  (qmul_congr (.eqRefl _)
      (qadd_congr (.eqRefl qone) (qmul_congr (.eqRefl _) (pole_factor_constant r c)))).eqTrans
    (GaussianRationalReciprocalZero.reciprocal_defect_zero (qsub c r))

/-- **The coefficient of the exponent `e ≤ K` of the pole germ does not depend on the degree
`d ≥ K`.** -/
theorem pole_germ_entry_low (r c d K e : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] entry (poleGerm r c d) (monus d e) ≐ entry (poleGerm r c K) (monus K e) :=
  reciprocal_table_entry_low (poleFactor r c) (reciprocal (qsub c r)) d K e
    (pole_factor_length r c) (pole_annihilated r c) hK he

/-- **The pole germs of the degrees `d` and `K ≤ d` at the same centre have the same jet of the
order `K`**: the hypotheses `jb`, `j0` of `FootLowerPolar.polar_chart_low`. -/
theorem pole_germ_jet (r c d K : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (poleGerm r c d) d (poleGerm r c K) K K := by
  unfold jetEqual
  ipra_enter [he0] with [hK] using [subst_poleGerm]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he hK)).eqTrans
    ((pole_germ_entry_low _ _ _ _ (var 0) hK he).eqTrans (exponent_inside _ _ _ he).eqSymm)

#print axioms reciprocal_table_entry_low
#print axioms reciprocal_table_jet
#print axioms pole_annihilated
#print axioms pole_germ_entry_low
#print axioms pole_germ_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetGerm
