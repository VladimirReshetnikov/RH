import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactDivides
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactQuotient
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactDegree
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsConstantBridge
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramMonicLists
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramCofactor
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramTable
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramBinomialRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics

/-!
# Values of products of monic rational lists, and the lead of the computed `Φ_m`

Notation: a rational coefficient list `C` (descending order, `C_0` the leading coefficient) of
length `c+1` stands for `C(X) = C_0·X^c + … + C_c`. Here

* `degreeOf C = length C − 1`;
* `monicOf C = monicList (tailRows C) (degreeOf C)`, the monic Gaussian list with leading one and
  the embedded coefficients `C_1, …, C_c` (the list the cyclotomic program divides by);
* `productOf S P`, the rational product list of `S` and `P`
  (`RationalPolynomialProductGaussianEmbedding.product`);
* `coefficients C N` the Gaussian list of the embedded coefficients of `C`.

Proved, for arbitrary terms:

* `monic_value`: if `C_0 = 1`, then `monicOf C` has the values of any Gaussian list whose entries
  are the embedded entries of `C`; in particular (`coefficients_value`) the values of `C` itself;
* `product_lead`, `product_value`: if `S_0 = P_0 = 1`, then `(S·P)_0 = 1` and
  `(monicOf (S·P))(z) = (monicOf S)(z)·(monicOf P)(z)` at every point `z`;
* `phi_lead`: **if the division at `m = k+1` is exact (`exactAt k`), the computed list `Φ_m` has
  leading coefficient one** (the leading kept quotient digit, `CyclotomicExactQuotient`);
* `phi_degree_positive`: `deg Φ_d ≥ 1` for `d ≥ 1` (`deg Φ_d = φ(d)` and `φ(d) ≥ 1`).

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeValues

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qone qone_canonical)
open GaussianTranslatedNonconstant (recode_eq zeroPrefix)
open RationalGaussianEmbedding (embed)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficients_length)
open RationalPolynomialBuffersGaussianEmbedding (embeddedEntries)
open RationalPolynomialProductGaussianEmbedding (product product_embedded_entries)
open CyclotomicRowsConstantBridge (monicList monic_list_length monic_list_lead sameEntries value_of_entries)
open CyclotomicProgramMonicLists (tailRows binomial_full_lookup strip_lookup keptIndex
  quotientDigits tail_rows_length tail_rows_shape)
open CyclotomicProgramCofactor (program_entry_match)
open CyclotomicProgramTable (cyclotomicList cyclotomicDegree)
open CyclotomicExactDivides (exactAt divisorList divisorDegree monic_entry_succ
  zero_case_list binomial_entry_value positive_list positive_divisor)
open CyclotomicExactQuotient (binomial_lead quotient_entry_lead)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Definitions -/

/-- The degree `length C − 1` of a coefficient list. -/
def degreeOf (C : PTm n) : PTm n := pred (length C)
/-- The monic Gaussian list of the rows of `C`. -/
def monicOf (C : PTm n) : PTm n := monicList (tailRows C) (degreeOf C)
/-- The rational product of two coefficient lists. -/
def productOf (S P : PTm n) : PTm n := product S P (degreeOf S) (degreeOf P)

ipra_subst degreeOf
ipra_subst monicOf
ipra_subst productOf

/-! ### Embedded entries -/

theorem embedded_at {C G L : PTm n} (i : PTm n) (h : Γ ⊢[PRAAx] embeddedEntries C G L)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx] embed (entry C i) ≐ entry G i := by
  ipra_elim h at i with [hi] using [embeddedEntries]

theorem embedded_congr {C G L L' : PTm n} (hL : Γ ⊢[PRAAx] L ≐ L')
    (h : Γ ⊢[PRAAx] embeddedEntries C G L) : Γ ⊢[PRAAx] embeddedEntries C G L' := by
  ipra_eqSubst (embeddedEntries (Syn.shift C) (Syn.shift G) (var 0)) using hL, h

theorem coefficients_embedded (C N : PTm n) : Γ ⊢[PRAAx] embeddedEntries C (coefficients C N) N := by
  unfold embeddedEntries; ipra_enter [hi] using [RationalPolynomialGaussianEmbedding.subst_coefficients]
  exact (coefficient_lookup _ _ (var 0) hi).eqSymm

/-! ### The monic list of a list with leading one -/

theorem monic_entry (C G i : PTm n) (hpos : Γ ⊢[PRAAx] length C ≐ succ (pred (length C)))
    (lead : Γ ⊢[PRAAx] embed (entry C zero) ≐ qone) (hE : Γ ⊢[PRAAx] embeddedEntries C G (length C))
    (hi : Γ ⊢[PRAAx] lt i (length C)) : Γ ⊢[PRAAx] entry (monicOf C) i ≐ entry G i := by
  ipra_cases zero_or_succ i as [hi0, his] with [hpos, lead, hE, hi]
  · unfold monicOf
    ipra_rw [hi0, monic_list_lead (tailRows C) (degreeOf C), ← lead,
      embedded_at zero hE (lt_congr hi0 (.eqRefl _) hi)]
  · ipra_rw [his, monic_entry_succ C (pred i) ((succ_monus_succ _ _).eqSymm.eqTrans (lt_congr his hpos hi)),
      embedded_at (succ (pred i)) hE (lt_congr his (.eqRefl _) hi)]

/-- **The monic list of a list with leading one has the values of its embedded coefficients.** -/
theorem monic_value (C G z : PTm n) (hpos : Γ ⊢[PRAAx] length C ≐ succ (pred (length C)))
    (lead : Γ ⊢[PRAAx] embed (entry C zero) ≐ qone) (hG : Γ ⊢[PRAAx] length G ≐ length C)
    (hE : Γ ⊢[PRAAx] embeddedEntries C G (length C)) :
    Γ ⊢[PRAAx] evaluate (monicOf C) z ≐ evaluate G z := by
  have same : Γ ⊢[PRAAx] sameEntries (monicOf C) G (length C) := by
    unfold sameEntries
    ipra_enter [hi] with [hpos, lead, hE]
    exact monic_entry _ _ _ hpos lead hE hi
  exact value_of_entries _ _ _ z ((monic_list_length _ _).eqTrans hpos.eqSymm) hG same

theorem coefficients_value (C z : PTm n) (hpos : Γ ⊢[PRAAx] length C ≐ succ (pred (length C)))
    (lead : Γ ⊢[PRAAx] embed (entry C zero) ≐ qone) :
    Γ ⊢[PRAAx] evaluate (monicOf C) z ≐ evaluate (coefficients C (succ (degreeOf C))) z :=
  monic_value C _ z hpos lead ((coefficients_length _ _).eqTrans hpos.eqSymm)
    (embedded_congr hpos.eqSymm (coefficients_embedded C _))

/-! ### Products -/

theorem product_length (S P : PTm n) :
    Γ ⊢[PRAAx] length (productOf S P) ≐ succ (degreeOf S + degreeOf P) :=
  RationalPolynomialProductGaussianEmbedding.product_length _ _ _ _

theorem product_degree (S P : PTm n) :
    Γ ⊢[PRAAx] degreeOf (productOf S P) ≐ degreeOf S + degreeOf P :=
  (congrPred (product_length S P)).eqTrans (pred_succ _)

theorem product_positive (S P : PTm n) :
    Γ ⊢[PRAAx] length (productOf S P) ≐ succ (pred (length (productOf S P))) :=
  (product_length S P).eqTrans (congrSucc (product_degree S P).eqSymm)

/-- **The leading coefficient of a product of lists with leading one is one.** -/
theorem product_lead (S P : PTm n) (leadS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone)
    (leadP : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone) :
    Γ ⊢[PRAAx] embed (entry (productOf S P) zero) ≐ qone := by
  let a := degreeOf S
  let b := degreeOf P
  let cS := coefficients S (succ a)
  let cP := coefficients P (succ b)
  have zp : Γ ⊢[PRAAx] zeroPrefix cP zero := by
    unfold zeroPrefix; ipra_enter [hi]; exact lt_zero_absurd _ hi
  have front := CyclotomicExactQuotient.product_front cS cP a b zero
    ((coefficient_lookup S (succ a) zero (zero_lt_succ _)).eqTrans leadS) zp (zero_le _)
  ipra_rw [embedded_at zero (product_embedded_entries (Γ := Γ) S P a b) (zero_lt_succ _), front,
    coefficient_lookup P (succ b) zero (zero_lt_succ _), leadP, recode_eq (Γ := Γ) qone qone_canonical]

/-- **The value of the monic list of a product** is the product of the values. -/
theorem product_value (S P z : PTm n) (hS : Γ ⊢[PRAAx] length S ≐ succ (pred (length S)))
    (hP : Γ ⊢[PRAAx] length P ≐ succ (pred (length P)))
    (leadS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone) (leadP : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone) :
    Γ ⊢[PRAAx] evaluate (monicOf (productOf S P)) z ≐
      qmul (evaluate (monicOf S) z) (evaluate (monicOf P) z) := by
  let a := degreeOf S
  let b := degreeOf P
  let R := productOf S P
  let G := GaussianRationalPolynomialProduct.product (coefficients S (succ a)) (coefficients P (succ b)) a b
  have hR : Γ ⊢[PRAAx] length R ≐ succ (a+b) := product_length S P
  have hG : Γ ⊢[PRAAx] length G ≐ length R :=
    (GaussianRationalPolynomialProduct.product_length _ _ _ _).eqTrans hR.eqSymm
  have E : Γ ⊢[PRAAx] embeddedEntries R G (length R) :=
    embedded_congr hR.eqSymm (product_embedded_entries S P a b)
  ipra_rw [monic_value R G z (product_positive S P) (product_lead S P leadS leadP) hG E,
    GaussianRationalPolynomialProduct.product_evaluation _ _ a b z (coefficients_length _ _)
      (coefficients_length _ _), ← coefficients_value S z hS leadS, ← coefficients_value P z hP leadP]

/-! ### The computed `Φ_m` -/

/-- **The leading coefficient of the computed `Φ_(k+1)` is one** when the division at `k+1` is exact. -/
theorem phi_lead (k : PTm n) (hExact : Γ ⊢[PRAAx] exactAt k) :
    Γ ⊢[PRAAx] embed (entry (cyclotomicList (succ k)) zero) ≐ qone := by
  ipra_cases zero_or_succ (divisorDegree k) as [hD0, hDs] with [hExact]
  · ipra_rw [zero_case_list k hD0, binomial_full_lookup k zero (zero_lt_succ _),
      ← binomial_entry_value k zero (zero_lt_succ _), binomial_lead k]
  · let Δ := (divisorDegree k ≐ succ (pred (divisorDegree k))) :: Γ
    let P := divisorList k; let D := divisorDegree k; let Q := quotientDigits P k
    have hD := positive_divisor k hDs
    have room : Δ ⊢[PRAAx] le (succ D) (succ (succ k)) :=
      Common.succ_le_succ (le_congr (.eqRefl _) (CyclotomicExactDegree.divisor_degree k) (le_add_right _ _))
    have one := quotient_entry_lead (CyclotomicExactDivides.divisorMonic k) D k hD (monic_list_length _ _)
      (monic_list_lead _ _) hExact room
    let i := zero + succ D
    have bound : Δ ⊢[PRAAx] le i (succ (succ k)) := le_congr (zero_add _).eqSymm (.eqRefl _) room
    have kept : Δ ⊢[PRAAx] keptIndex D k zero ≐ i :=
      RationalArithmetic.select_zero _ _ _ ((Common.congrSg bound).eqTrans Signum.sg_zero)
    have hi : Δ ⊢[PRAAx] lt i (succ (succ (succ k))) := by ipra_le! with [bound]
    have a := (entry_congr (positive_list k hDs) (.eqRefl _)).eqTrans
      ((strip_lookup Q D k zero (zero_lt_succ _)).eqTrans (entry_congr (entry_congr (.eqRefl _) kept) (.eqRefl _)))
    have f := program_entry_match (tailRows P) D k i hD (tail_rows_length P) (tail_rows_shape P) hi
    exact (RationalGaussianEmbedding.embed_congr a).eqTrans
      ((CyclotomicProgramBinomialRows.row_list_entry Q _ i hi).eqSymm.eqTrans
        (f.eqTrans ((entry_congr (.eqRefl _) (zero_add _)).eqTrans one)))

/-- `deg Φ_d ≥ 1` for every `d ≥ 1`. -/
theorem phi_degree_positive (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (cyclotomicDegree d) := by
  ipra_le! with [CyclotomicExactDegree.cyclotomic_degree_phi d hd,
    LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hd)]

/-- The computed lists are nonempty. -/
theorem phi_positive (d : PTm n) :
    Γ ⊢[PRAAx] length (cyclotomicList d) ≐ succ (pred (length (cyclotomicList d))) :=
  Common.pos_of_one_le (CyclotomicProgramTable.cyclotomic_list_good d).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeValues
