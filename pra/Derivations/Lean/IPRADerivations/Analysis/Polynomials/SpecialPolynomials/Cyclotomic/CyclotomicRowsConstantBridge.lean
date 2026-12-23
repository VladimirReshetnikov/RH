import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorDerivativeRemainder
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsProductDecomposition
import IPRADerivations.Core.LogicTactics

/-!
# From the Gaussian cyclotomic derivative identity to the rational constant remainder

Notation: `F` is a list of `f` rational rows of length one, standing for the monic polynomial
`F(Y) = Y^f + F_0·Y^(f−1) + … + F_(f−1)`; `monicList F f` is its Gaussian coefficient list (length
`f+1`, leading coefficient one, `F_r` at place `r+1`). A row list `G` of `f` rows stands for
`G_0·Y^(f−1) + … + G_(f−1)`, with Gaussian coefficient list `rowList G f`. `n = k+1`.

`Analysis.GaussianPowerFactorDerivativeRemainder.derivative_product_remainder_coefficients` works on
Gaussian coefficient lists: if the monic division of `X^n − 1` by `Φ = monicList F f` leaves
remainder zero (`zeroRemainder Φ f k`), then the reductions modulo `Φ` of `X·Φ'` and of the computed
cofactor `(X^n − 1)/Φ` multiply, modulo `Φ`, to the constant `n`. The final-level discriminant
(`FinalLevelDifferentNorm.discriminant_of_cofactor_remainder`) asks instead for the rational row
statement `constantValues`: the rational product remainder `productRemainder F G H f` has
coefficients `(0, …, 0, n)`.

Proved:

* `decomposition_point`, `same_decomposition`: the rational product remainder and the Gaussian
  reduced product remainder are remainders of the same product modulo `Φ`, at every point;
* `remainder_entries`: hence their coefficients agree (uniqueness of the monic remainder,
  `GaussianRationalMonicRemainderUniqueness.remainder_coefficients_unique_lengths`);
* `constant_entry`: the coefficients of the Gaussian constant `n` are those of
  `constantValues … (embed (natCode n))`;
* `constant_of_cyclotomic_rows`: **the bridge**. From `zeroRemainder Φ f k` and the two
  coefficient matches below, `constantValues (embedRows (productRemainder F G H f) f one) f 0
  (embed (natCode q))` for every `q = k+1`.

Hypotheses that remain in `constant_of_cyclotomic_rows`, besides `1 ≤ f`, `length F = f` and the
row shape of `F`:

* `divides : zeroRemainder Φ f k`: `Φ` divides `X^(k+1) − 1` (the Gaussian monic division leaves
  remainder zero);
* `gMatch`: the coefficients of the rows `G` are those of `X·Φ'` reduced modulo `Φ`
  (`derivativeRemainder F f`);
* `hMatch`: the coefficients of the rows `H` are those of the computed cofactor reduced modulo
  `Φ` (`cofactorRemainder F f k`).

Nothing here says that `Φ` is the cyclotomic polynomial: any monic divisor of `X^n − 1` works.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd evaluate canonical)
open GaussianRationalSyntheticDivision (qone canonicalCoefficients)
open GaussianPolynomialMonicCompanion (rowShape values monicValues values_lookup values_length
  monic_length monic_head)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder constant singleton singleton_lookup
  singleton_length)
open GaussianRationalMonicProductRemainder (reducedProduct reducedProductRemainder)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianPowerFactorMonicQuotient (cofactor zeroRemainder)
open GaussianRationalEulerDerivative (eulerCoefficients)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open GaussianMonicCyclicBasis (basis)
open RationalMonicConstantNorm (constantValues)
open RationalMonicSplitProduct (productRemainder)
open RationalGaussianEmbedding (embed scalarZero)
open CyclotomicRowsProductDecomposition (productQuotient product_quotient_length
  product_remainder_decomposition)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The Gaussian data of a monic row list -/

/-- The Gaussian coefficient list of the monic polynomial of the rows `F`. -/
def monicList (F f : PTm n) : PTm n := monicValues (embedRows F f one) f atZero
/-- The Gaussian coefficient list of the rows `G`. -/
def rowList (G f : PTm n) : PTm n := values (embedRows G f one) f atZero
/-- `X·Φ'` reduced modulo `Φ`. -/
def derivativeRemainder (F f : PTm n) : PTm n :=
  reducedRemainder (monicList F f) (eulerCoefficients (monicList F f) f) f f
/-- The computed cofactor `(X^(k+1) − 1)/Φ` reduced modulo `Φ`. -/
def cofactorRemainder (F f k : PTm n) : PTm n :=
  reducedRemainder (monicList F f) (cofactor (monicList F f) f k) f (succ (succ k))
/-- The Gaussian product of the two reductions, reduced again modulo `Φ`. -/
def gaussianRemainder (F f k : PTm n) : PTm n :=
  reducedProductRemainder (monicList F f) (eulerCoefficients (monicList F f) f)
    (cofactor (monicList F f) f k) f f (succ (succ k))
/-- Its quotient. -/
def gaussianQuotient (F f k : PTm n) : PTm n :=
  reducedQuotient (monicList F f) (reducedProduct (monicList F f) (eulerCoefficients (monicList F f) f)
    (cofactor (monicList F f) f k) f f (succ (succ k))) f (pred f+pred f)
/-- The first `L` entries of `A` and of `B` agree. -/
def sameEntries (A B L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))

ipra_subst monicList
ipra_subst rowList
ipra_subst derivativeRemainder
ipra_subst cofactorRemainder
ipra_subst gaussianRemainder
ipra_subst gaussianQuotient
ipra_subst sameEntries [Syn.subst_shift, Syn.shift_subst]

theorem monic_list_length (F f : PTm n) : Γ ⊢[PRAAx] length (monicList F f) ≐ succ f :=
  monic_length _ _ _

theorem monic_list_lead (F f : PTm n) : Γ ⊢[PRAAx] entry (monicList F f) zero ≐ qone :=
  monic_head _ _ _

theorem row_list_length (G f : PTm n) : Γ ⊢[PRAAx] length (rowList G f) ≐ f := values_length _ _ _

theorem row_list_canonical (G f : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (rowList G f) := by
  unfold canonicalCoefficients
  ipra_enter [hi]
  exact GaussianRationalHorner.canonical_congr
    (values_lookup _ _ _ _ (lt_congr (.eqRefl _) (values_length _ _ _) hi))
    (GaussianRationalHorner.horner_canonical _ _ _)

/-- Lists that agree on their common length have the same value at every point. -/
theorem value_of_entries (A B L z : PTm n) (hA : Γ ⊢[PRAAx] length A ≐ L)
    (hB : Γ ⊢[PRAAx] length B ≐ L) (h : Γ ⊢[PRAAx] sameEntries A B L) :
    Γ ⊢[PRAAx] evaluate A z ≐ evaluate B z := by
  unfold evaluate
  ipra_rw [hA, hB]
  exact GaussianRationalLinearProduct.horner_ext A B z L L h (le_refl _)

/-! ### The two remainders of the same product -/

/-- At every point, the rational and the Gaussian remainder decompose the same product. -/
theorem decomposition_point (F G H f k z : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (gMatch : Γ ⊢[PRAAx] sameEntries (rowList G f) (derivativeRemainder F f) f)
    (hMatch : Γ ⊢[PRAAx] sameEntries (rowList H f) (cofactorRemainder F f k) f) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (monicList F f) z) (evaluate (productQuotient F G H f) z))
        (evaluate (rowList (productRemainder F G H f) f) z) ≐
      qadd (qmul (evaluate (monicList F f) z) (evaluate (gaussianQuotient F f k) z))
        (evaluate (gaussianRemainder F f k) z) := by
  let Ga := derivativeRemainder F f
  let Gb := cofactorRemainder F f k
  have pos := Common.pos_of_one_le hf
  have prod := GaussianRationalPolynomialProduct.product_evaluation Ga Gb (pred f) (pred f) z
    ((GaussianRationalMonicReduction.remainder_length _ _ _ _).eqTrans pos)
    ((GaussianRationalMonicReduction.remainder_length _ _ _ _).eqTrans pos)
  have red := GaussianRationalMonicReduction.reduction_evaluation (monicList F f)
    (GaussianRationalPolynomialProduct.product Ga Gb (pred f) (pred f)) f (pred f+pred f) z hf
    (monic_list_length F f) (monic_list_lead F f) (GaussianRationalPolynomialProduct.product_length _ _ _ _)
  exact (product_remainder_decomposition F G H f z hf len fRows).eqSymm.eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr
      (value_of_entries (rowList G f) Ga f z (row_list_length G f)
        (GaussianRationalMonicReduction.remainder_length _ _ _ _) gMatch)
      (value_of_entries (rowList H f) Gb f z (row_list_length H f)
        (GaussianRationalMonicReduction.remainder_length _ _ _ _) hMatch)).eqTrans
      (prod.eqSymm.eqTrans red))

theorem same_decomposition (F G H f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (gMatch : Γ ⊢[PRAAx] sameEntries (rowList G f) (derivativeRemainder F f) f)
    (hMatch : Γ ⊢[PRAAx] sameEntries (rowList H f) (cofactorRemainder F f k) f) :
    Γ ⊢[PRAAx] sameDecomposition (monicList F f) (productQuotient F G H f) (gaussianQuotient F f k)
      (rowList (productRemainder F G H f) f) (gaussianRemainder F f k) := by
  unfold sameDecomposition
  ipra_enter with [hf, len, fRows, gMatch, hMatch]
  exact decomposition_point (Syn.shift F) (Syn.shift G) (Syn.shift H) (Syn.shift f) (Syn.shift k)
    (var 0) hf len fRows gMatch hMatch

/-- The coefficients of the rational product remainder are those of the Gaussian one. -/
theorem remainder_entries (F G H f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (gMatch : Γ ⊢[PRAAx] sameEntries (rowList G f) (derivativeRemainder F f) f)
    (hMatch : Γ ⊢[PRAAx] sameEntries (rowList H f) (cofactorRemainder F f k) f) :
    Γ ⊢[PRAAx] sameEntries (rowList (productRemainder F G H f) f) (gaussianRemainder F f k) f :=
  remainder_coefficients_unique_lengths (monicList F f) (productQuotient F G H f)
    (gaussianQuotient F f k) (rowList (productRemainder F G H f) f) (gaussianRemainder F f k) f
    (pred f+pred f) (succ (pred f+pred f)) (monic_list_length F f) (monic_list_lead F f)
    (product_quotient_length F G H f) (GaussianRationalMonicReduction.quotient_length _ _ _ _)
    (row_list_length _ _) (GaussianRationalMonicReduction.remainder_length _ _ _ _)
    (row_list_canonical _ _) (GaussianRationalMonicReduction.remainder_canonical _ _ _ _)
    (same_decomposition F G H f k hf len fRows gMatch hMatch)

/-! ### The constant -/

theorem natural_canonical (K : PTm n) : Γ ⊢[PRAAx] canonical (naturalPoint K) :=
  GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)

/-- The coefficients of the Gaussian constant `K` of length `f` are the multiples of the
coefficient vector of one by `K`. -/
theorem constant_entry (f K q i : PTm n) (hf : Γ ⊢[PRAAx] le one f) (order : Γ ⊢[PRAAx] K ≐ q)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (constant (naturalPoint K) f) i ≐ qmul (basis f zero i) (embed (natCode q)) := by
  have pos := Common.pos_of_one_le hf
  have value : Γ ⊢[PRAAx] qmul qone (embed (natCode q)) ≐ naturalPoint K := by
    ipra_rw [← order, GaussianExponentialRealPartMajorant.embed_natural K]
    ipra_gauss_eq with [natural_canonical K]
  have hlen : Γ ⊢[PRAAx] lt i (pred f+length (singleton (naturalPoint K))) :=
    lt_congr (.eqRefl _) ((pos.eqTrans (by ipra_ring)).eqTrans (congrAdd (.eqRefl _) (singleton_length _).eqSymm)) hi
  ipra_rw [GaussianRationalPolynomialBuffers.pad_lookup _ _ _ hlen] using [constant]
  ipra_rcases lt_or_le i (pred f) as hlt | hle
  · have miss : lt i (pred f) :: Γ ⊢[PRAAx] neg (i+succ zero ≐ f) := .impI (lt_irrefl (pred f) _ (lt_congr
      (succ_inj ((Prf.hyp0.eqTrans pos.wk.wk).eqSymm.eqTrans (by ipra_ring)).eqSymm) (.eqRefl _) Prf.hyp1))
    ipra_rw [GaussianRationalPolynomialBuffers.pad_coefficient_before _ _ _ hlt,
      GaussianRationalLagrangeCardinals.delta_unequal _ _ miss]
    ipra_gauss_eq
  · have at_p : le (pred f) i :: Γ ⊢[PRAAx] i ≐ pred f :=
      le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans (le_congr (.eqRefl _) pos hi)).wk hle
    have hit : le (pred f) i :: Γ ⊢[PRAAx] i+succ zero ≐ f :=
      ((by ipra_ring : le (pred f) i :: Γ ⊢[PRAAx] i+succ zero ≐ succ i).eqTrans (congrSucc at_p)).eqTrans pos.wk.eqSymm
    ipra_rw [GaussianRationalPolynomialBuffers.pad_coefficient_after _ _ _ hle,
      monus_eq_zero_of_eq at_p.eqSymm, singleton_lookup _,
      GaussianRationalLagrangeCardinals.delta_equal _ _ hit]
    exact value.wk.eqSymm

/-! ### The bridge -/

theorem entries_at (A B L i : PTm n) (h : Γ ⊢[PRAAx] sameEntries A B L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry A i ≐ entry B i := .impE (by simpa [sameEntries] using h.allE i) hi

/-- The coefficient at place `i < f` of the rational product remainder. -/
theorem constant_point (F G H f k q i : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (order : Γ ⊢[PRAAx] succ k ≐ q)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F f) f k)
    (gMatch : Γ ⊢[PRAAx] sameEntries (rowList G f) (derivativeRemainder F f) f)
    (hMatch : Γ ⊢[PRAAx] sameEntries (rowList H f) (cofactorRemainder F f k) f)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (rowList (productRemainder F G H f) f) i ≐
      qmul (basis f zero i) (embed (natCode q)) := by
  have rows := remainder_entries F G H f k hf len fRows gMatch hMatch
  have gauss : Γ ⊢[PRAAx] sameEntries (gaussianRemainder F f k) (constant (naturalPoint (succ k)) f) f :=
    GaussianPowerFactorDerivativeRemainder.derivative_product_remainder_coefficients
      (monicList F f) f k hf (monic_list_length F f) (monic_list_lead F f) divides
  ipra_rw [entries_at _ _ _ _ rows hi, entries_at _ _ _ _ gauss hi]
  exact constant_entry f (succ k) q i hf order hi

/-- **The constant remainder of the rational rows.** If the monic polynomial `Φ` of the rows `F`
divides `X^(k+1) − 1`, and the rows `G`, `H` have the coefficients of `X·Φ'` and of the cofactor,
both reduced modulo `Φ`, then the rational product remainder of `G·H` modulo `F` is the constant
`q = k+1`, in the form required by `discriminant_of_cofactor_remainder`. -/
theorem constant_of_cyclotomic_rows (F G H f k q : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (order : Γ ⊢[PRAAx] succ k ≐ q)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F f) f k)
    (gMatch : Γ ⊢[PRAAx] sameEntries (rowList G f) (derivativeRemainder F f) f)
    (hMatch : Γ ⊢[PRAAx] sameEntries (rowList H f) (cofactorRemainder F f k) f) :
    Γ ⊢[PRAAx] constantValues (embedRows (productRemainder F G H f) f one) f atZero
      (embed (natCode q)) := by
  unfold constantValues
  ipra_enter [hi] with [hf, len, fRows, order, divides, gMatch, hMatch]
  exact constant_point (Syn.shift F) (Syn.shift G) (Syn.shift H) (Syn.shift f) (Syn.shift k)
    (Syn.shift q) (var 0) hf len fRows order divides gMatch hMatch hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge
