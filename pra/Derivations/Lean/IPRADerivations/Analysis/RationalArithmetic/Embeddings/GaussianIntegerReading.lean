import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Foundations.SequenceBounds

/-!
# The integer read from a Gaussian scalar code, and its size

For a Gaussian scalar code `q`, `integerPos q` and `integerNeg q` are the two parts of the
numerator of the real part of the canonical recoding of `q`. `integral q` is the quantifier-free
formula saying that `q` has the value of the integer `integerPos q - integerNeg q`:

    recode q ≐ signed (integerPos q) (integerNeg q).

Statements, for arbitrary terms in an arbitrary context:

* `integer_parts_of_reading`: if `recode q` is the scalar of any signed pair `(p, r)`, then
  `integerPos q = p ∸ r` and `integerNeg q = r ∸ p`;
* `integral_of_reading`: in that case `integral q` holds;
* `integer_parts_le`: in that case `integerPos q + integerNeg q ≤ q`: the absolute value of the
  integer is at most the code. This is the object form of
  `TerminalFillingCoefficientCap.natAbs_le_scalar_code`;
* `integral_zero`, `integral_one`, `integral_add`, `integral_mul`: the Gaussian zero and one are
  integral, and sums and products of integral codes are integral.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegerReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative qnegative_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul qadd_canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues
  (qadd_recode_left qadd_recode_right qmul_recode_left qmul_recode_right)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qone qone_canonical qzero_canonical qadd_congr qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (recode_pair rational_equal_of_scalar_recode rational_cross)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open SourceCoefficientReductionSignedScalar
  (signed signed_congr signed_add signed_neg signed_mul signed_zero signed_one code_numerator code_denominator recode_code)
open LeanProofs.IPRA.Foundations.SequenceBounds (first_projection_le second_projection_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The positive part of the numerator of the real part of the canonical recoding of `q`. -/
def integerPos (q : PTm n) : PTm n := fstT (fstT (fstT (recode q)))

/-- The negative part of the numerator of the real part of the canonical recoding of `q`. -/
def integerNeg (q : PTm n) : PTm n := sndT (fstT (fstT (recode q)))

ipra_subst integerPos
ipra_subst integerNeg

/-- The Gaussian scalar code `q` has the value of the integer `integerPos q - integerNeg q`. -/
def integral (q : PTm n) : Fm PTm n := recode q ≐ signed (integerPos q) (integerNeg q)

ipra_subst integral

/-- If the recoding of `q` is the scalar of a signed pair, the two parts read from `q` are the
normalized parts of that pair. -/
theorem integer_parts_of_reading (q p r : PTm n) (h : Γ ⊢[PRAAx] recode q ≐ signed p r) :
    Γ ⊢[PRAAx] (integerPos q ≐ monus p r) ⋏ (integerNeg q ≐ monus r p) :=
  let parts : Γ ⊢[PRAAx] fstT (fstT (recode q)) ≐ pairT (monus p r) (monus r p) :=
    (congrFst ((congrFst h).eqTrans ((fst_pair _ _).eqTrans (recode_code _)))).eqTrans (fst_pair _ _)
  .andI ((congrFst parts).eqTrans (fst_pair _ _)) ((congrSnd parts).eqTrans (snd_pair _ _))

/-- A code whose recoding is the scalar of some signed pair is integral. -/
theorem integral_of_reading (q p r : PTm n) (h : Γ ⊢[PRAAx] recode q ≐ signed p r) :
    Γ ⊢[PRAAx] integral q :=
  let parts := integer_parts_of_reading q p r h
  h.eqTrans (signed_congr (by ipra_lc natEq parts.andE₂ - natEq parts.andE₁ - natEq (monus_max (Γ := Γ) p r)))

/-- The absolute value of the integer read from a code is at most the code. -/
theorem integer_parts_le (q p r : PTm n) (h : Γ ⊢[PRAAx] recode q ≐ signed p r) :
    Γ ⊢[PRAAx] le (integerPos q + integerNeg q) q := by
  have parts := integer_parts_of_reading q p r h
  have cross := ZT.toZ_eq (rational_cross _ _ (rational_equal_of_scalar_recode _ _
    (((congrFst (recode_pair q)).eqTrans (fst_pair _ _)).eqSymm.eqTrans ((congrFst h).eqTrans (fst_pair _ _)))))
  simp [ZT.toZ_eq (code_numerator (Γ := Γ) ⟨p, r⟩), natEq (code_denominator (Γ := Γ) ⟨p, r⟩)] at cross
  simp [numeratorOf, ZT.toZ] at cross
  have value : Γ ⊢[PRAAx] fstT (fstT (fstT q)) + r * denominatorOf (fstT q) ≐
      p * denominatorOf (fstT q) + sndT (fstT (fstT q)) := by
    apply deriveNat; ipra_simps; linear_combination cross
  have dpos : Γ ⊢[PRAAx] le one (denominatorOf (fstT q)) := Common.one_le_succ _
  refine le_congr (congrAdd parts.andE₁ parts.andE₂).eqSymm (.eqRefl _) (.orE (le_total p r) ?_ ?_)
  · have shape : le p r :: Γ ⊢[PRAAx] sndT (fstT (fstT q)) ≐
        fstT (fstT (fstT q)) + monus r p * denominatorOf (fstT q) := by
      ipra_lc -natEq value.wk + 𝔞 (denominatorOf (fstT q)) * natEq (eq_add_of_le Prf.hyp0)
    exact le_congr ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _)
      (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul (le_refl _) dpos.wk))
        (le_trans (le_congr (.eqRefl _) shape.eqSymm (le_add_left _ _))
          (le_trans (second_projection_le _) (le_trans (first_projection_le _) (first_projection_le q)))))
  · have shape : le r p :: Γ ⊢[PRAAx] fstT (fstT (fstT q)) ≐
        sndT (fstT (fstT q)) + monus p r * denominatorOf (fstT q) := by
      ipra_lc natEq value.wk + 𝔞 (denominatorOf (fstT q)) * natEq (eq_add_of_le Prf.hyp0)
    exact le_congr ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)).eqSymm (.eqRefl _)
      (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul (le_refl _) dpos.wk))
        (le_trans (le_congr (.eqRefl _) shape.eqSymm (le_add_left _ _))
          (le_trans (first_projection_le _) (le_trans (first_projection_le _) (first_projection_le q)))))

/-! ## Closure -/

theorem integral_zero : Γ ⊢[PRAAx] integral (qzero : PTm n) :=
  integral_of_reading _ zero zero ((recode_eq _ qzero_canonical).eqTrans signed_zero.eqSymm)

theorem integral_one : Γ ⊢[PRAAx] integral (qone : PTm n) :=
  integral_of_reading _ one zero ((recode_eq _ qone_canonical).eqTrans signed_one.eqSymm)

/-- Equal codes are integral together. -/
theorem integral_congr {q q' : PTm n} (e : Γ ⊢[PRAAx] q ≐ q') (h : Γ ⊢[PRAAx] integral q) :
    Γ ⊢[PRAAx] integral q' :=
  integral_of_reading q' _ _ ((recode_congr e).eqSymm.eqTrans h)

/-- Codes with the same canonical recoding are integral together. -/
theorem integral_of_recode {q q' : PTm n} (e : Γ ⊢[PRAAx] recode q ≐ recode q')
    (h : Γ ⊢[PRAAx] integral q) : Γ ⊢[PRAAx] integral q' :=
  integral_of_reading q' _ _ (e.eqSymm.eqTrans h)

/-- The Gaussian sum of two integral codes is integral. -/
theorem integral_add (a b : PTm n) (ha : Γ ⊢[PRAAx] integral a) (hb : Γ ⊢[PRAAx] integral b) :
    Γ ⊢[PRAAx] integral (qadd a b) :=
  integral_of_reading _ _ _ ((recode_eq _ (qadd_canonical a b)).eqTrans
    ((qadd_recode_left a b).eqSymm.eqTrans ((qadd_recode_right _ b).eqSymm.eqTrans
      ((qadd_congr ha hb).eqTrans (signed_add _ _ _ _)))))

/-- The Gaussian product of two integral codes is integral. -/
theorem integral_mul (a b : PTm n) (ha : Γ ⊢[PRAAx] integral a) (hb : Γ ⊢[PRAAx] integral b) :
    Γ ⊢[PRAAx] integral (qmul a b) :=
  integral_of_reading _ _ _ ((recode_eq _ (qmul_canonical a b)).eqTrans
    ((qmul_recode_left a b).eqSymm.eqTrans ((qmul_recode_right _ b).eqSymm.eqTrans
      ((qmul_congr ha hb).eqTrans (signed_mul _ _ _ _)))))

/-- Gaussian negation respects the integer reading, even on raw codes. -/
theorem integral_negative (q : PTm n) (h : Γ ⊢[PRAAx] integral q) :
    Γ ⊢[PRAAx] integral (qnegative q) :=
  integral_of_reading _ _ _ ((recode_eq _ (qnegative_canonical q)).eqTrans
    ((RationalGaussianEmbedding.negative_recode q).eqSymm.eqTrans
      ((RationalGaussianEmbedding.negative_congr h).eqTrans (signed_neg _ _))))

/-- A selection between two integral codes by a sign bit is integral. -/
theorem integral_select (x a b : PTm n) (ha : Γ ⊢[PRAAx] integral a) (hb : Γ ⊢[PRAAx] integral b) :
    Γ ⊢[PRAAx] integral (RationalArithmetic.select (sg x) a b) :=
  .orE (Common.sg_zero_or_one x)
    (integral_congr (RationalArithmetic.select_zero _ a b Prf.hyp0).eqSymm ha.wk)
    (integral_congr (RationalArithmetic.select_one _ a b Prf.hyp0).eqSymm hb.wk)

/-- A Gaussian finite sum of integral terms is integral. The term hypothesis is a derivation under
the index binder. -/
theorem integral_sum (t : PTm 2) (m x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ integral (inst2 t (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] integral (GaussianRationalFiniteSum.sum t m x) := by
  ipra_qfind_upto m with (integral (GaussianRationalFiniteSum.sum t (var 0) (Syn.shift x)))
  · exact integral_congr (GaussianRationalFiniteSum.sum_zero (Γ := Γ) t x).eqSymm integral_zero
  · exact integral_congr (GaussianRationalFiniteSum.sum_succ t (var 0) _).eqSymm
      (integral_add _ _ Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegerReading
