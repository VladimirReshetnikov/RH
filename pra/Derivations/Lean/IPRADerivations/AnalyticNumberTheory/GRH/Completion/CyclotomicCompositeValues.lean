import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicFactorPrimeExact
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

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
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq zeroPrefix)
open RationalGaussianEmbedding (embed)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficients_length)
open RationalPolynomialBuffersGaussianEmbedding (embeddedEntries)
open RationalPolynomialProductGaussianEmbedding (product product_embedded_entries)
open CyclotomicRowsConstantBridge (monicList monic_list_length monic_list_lead sameEntries
  value_of_entries rowList)
open CyclotomicProgramMonicLists (tailRows binomialFull binomial_full_lookup strip_lookup keptIndex
  quotientDigits tail_rows_length tail_rows_shape)
open CyclotomicProgramCofactor (program_entry_match)
open CyclotomicProgramTable (table cyclotomicList cyclotomicDegree)
open CyclotomicExactDivides (exactAt divisorList divisorDegree exactQuotient monic_entry_succ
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
  have rule : Γ ⊢[PRAAx] lt i L ⟶ embed (entry C i) ≐ entry G i := by
    simpa [embeddedEntries] using h.allE i
  exact .impE rule hi

theorem embedded_congr {C G L L' : PTm n} (hL : Γ ⊢[PRAAx] L ≐ L')
    (h : Γ ⊢[PRAAx] embeddedEntries C G L) : Γ ⊢[PRAAx] embeddedEntries C G L' := by
  have out := Prf.eqSubst (Ax := PRAAx) (Γ := Γ) (embeddedEntries (var 0) (var 1) (var 2) : Fm PTm 3)
    ![C, G, L] ![C, G, L'] (fun i => by fin_cases i; exact .eqRefl _; exact .eqRefl _; exact hL)
    (by simpa using h)
  simpa using out

theorem coefficients_embedded (C N : PTm n) : Γ ⊢[PRAAx] embeddedEntries C (coefficients C N) N := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift, RationalPolynomialGaussianEmbedding.subst_coefficients] using
    (coefficient_lookup (Syn.shift C) (Syn.shift N) (var 0) Prf.hyp0).eqSymm

/-! ### The monic list of a list with leading one -/

theorem monic_entry (C G i : PTm n) (hpos : Γ ⊢[PRAAx] length C ≐ succ (pred (length C)))
    (lead : Γ ⊢[PRAAx] embed (entry C zero) ≐ qone) (hE : Γ ⊢[PRAAx] embeddedEntries C G (length C))
    (hi : Γ ⊢[PRAAx] lt i (length C)) : Γ ⊢[PRAAx] entry (monicOf C) i ≐ entry G i := by
  refine .orE (zero_or_succ i) ?_ ?_
  · have at0 : (i ≐ zero) :: Γ ⊢[PRAAx] embed (entry C zero) ≐ entry G zero :=
      embedded_at zero hE.wk (lt_congr Prf.hyp0 (.eqRefl _) hi.wk)
    exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans ((monic_list_lead _ _).eqTrans (lead.wk.eqSymm.eqTrans
      (at0.eqTrans (entry_congr (.eqRefl _) Prf.hyp0.eqSymm))))
  · let Δ := (i ≐ succ (pred i)) :: Γ
    have hi' : Δ ⊢[PRAAx] lt (succ (pred i)) (succ (pred (length C))) := lt_congr Prf.hyp0 hpos.wk hi.wk
    have hr : Δ ⊢[PRAAx] lt (pred i) (pred (length C)) := (succ_monus_succ _ _).eqSymm.eqTrans hi'
    have tail : Δ ⊢[PRAAx] entry (monicOf C) (succ (pred i)) ≐ embed (entry C (succ (pred i))) :=
      monic_entry_succ C (pred i) hr
    have at1 : Δ ⊢[PRAAx] embed (entry C (succ (pred i))) ≐ entry G (succ (pred i)) :=
      embedded_at _ hE.wk (lt_congr Prf.hyp0 (.eqRefl _) hi.wk)
    exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans (tail.eqTrans (at1.eqTrans
      (entry_congr (.eqRefl _) Prf.hyp0.eqSymm)))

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
  have E := product_embedded_entries (Γ := Γ) S P a b
  have at0 : Γ ⊢[PRAAx] embed (entry (productOf S P) zero) ≐
      entry (GaussianRationalPolynomialProduct.product cS cP a b) zero :=
    embedded_at zero E (zero_lt_succ _)
  have leadC : Γ ⊢[PRAAx] entry cS zero ≐ qone :=
    (coefficient_lookup S (succ a) zero (zero_lt_succ _)).eqTrans leadS
  have zp : Γ ⊢[PRAAx] zeroPrefix cP zero := by
    unfold zeroPrefix
    refine .allI (.impI ?_)
    simp only [Syn.shift, PTm.subst_zero]
    exact lt_zero_absurd _ Prf.hyp0
  have front := CyclotomicExactQuotient.product_front cS cP a b zero leadC zp (zero_le _)
  exact at0.eqTrans (front.eqTrans ((recode_congr ((coefficient_lookup P (succ b) zero
    (zero_lt_succ _)).eqTrans leadP)).eqTrans (recode_eq _ qone_canonical)))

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
  have v := monic_value R G z (product_positive S P) (product_lead S P leadS leadP) hG E
  exact v.eqTrans ((GaussianRationalPolynomialProduct.product_evaluation _ _ a b z (coefficients_length _ _)
    (coefficients_length _ _)).eqTrans
      (qmul_congr (coefficients_value S z hS leadS).eqSymm (coefficients_value P z hP leadP).eqSymm))

/-! ### The computed `Φ_m` -/

/-- **The leading coefficient of the computed `Φ_(k+1)` is one** when the division at `k+1` is exact. -/
theorem phi_lead (k : PTm n) (hExact : Γ ⊢[PRAAx] exactAt k) :
    Γ ⊢[PRAAx] embed (entry (cyclotomicList (succ k)) zero) ≐ qone := by
  refine .orE (zero_or_succ (divisorDegree k)) ?_ ?_
  · have h0 : (divisorDegree k ≐ zero) :: Γ ⊢[PRAAx] lt zero (succ (succ k)) := zero_lt_succ _
    exact (RationalGaussianEmbedding.embed_congr ((entry_congr (zero_case_list k Prf.hyp0) (.eqRefl _)).eqTrans
      (binomial_full_lookup k zero h0))).eqTrans
        ((binomial_entry_value k zero h0).eqSymm.eqTrans (binomial_lead k))
  · let Δ := (divisorDegree k ≐ succ (pred (divisorDegree k))) :: Γ
    let P := divisorList k
    let D := divisorDegree k
    let Q := quotientDigits P k
    have hDs : Δ ⊢[PRAAx] D ≐ succ (pred D) := Prf.hyp0
    have hD : Δ ⊢[PRAAx] le one D := positive_divisor k hDs
    have room0 : Δ ⊢[PRAAx] le D (succ k) :=
      le_congr (.eqRefl _) (CyclotomicExactDegree.divisor_degree k) (le_add_right _ _)
    have room : Δ ⊢[PRAAx] le (succ D) (succ (succ k)) := Common.succ_le_succ room0
    have one : Δ ⊢[PRAAx] entry (exactQuotient k) (succ D) ≐ qone :=
      quotient_entry_lead (CyclotomicExactDivides.divisorMonic k) D k hD (monic_list_length _ _)
        (monic_list_lead _ _) hExact.wk room
    let i := zero + succ D
    have hiD : Δ ⊢[PRAAx] i ≐ succ D := zero_add _
    have bound : Δ ⊢[PRAAx] le i (succ (succ k)) := le_congr hiD.eqSymm (.eqRefl _) room
    have kept : Δ ⊢[PRAAx] keptIndex D k zero ≐ i :=
      RationalArithmetic.select_zero _ _ _ ((Common.congrSg bound).eqTrans Signum.sg_zero)
    have hi : Δ ⊢[PRAAx] lt i (succ (succ (succ k))) := Common.lt_succ_of_le bound
    have hs0 : Δ ⊢[PRAAx] lt zero (succ (monus (succ k) D)) := zero_lt_succ _
    have a : Δ ⊢[PRAAx] entry (cyclotomicList (succ k)) zero ≐ entry (entry Q i) zero :=
      (entry_congr (positive_list k hDs) (.eqRefl _)).eqTrans ((strip_lookup Q D k zero hs0).eqTrans
        (entry_congr (entry_congr (.eqRefl _) kept) (.eqRefl _)))
    have d : Δ ⊢[PRAAx] entry (rowList Q (succ (succ (succ k)))) i ≐ embed (entry (entry Q i) zero) :=
      CyclotomicProgramBinomialRows.row_list_entry Q _ i hi
    have f : Δ ⊢[PRAAx] entry (rowList Q (succ (succ (succ k)))) i ≐ entry (exactQuotient k) i :=
      program_entry_match (tailRows P) D k i hD (tail_rows_length P) (tail_rows_shape P) hi
    exact (RationalGaussianEmbedding.embed_congr a).eqTrans (d.eqSymm.eqTrans
      (f.eqTrans ((entry_congr (.eqRefl _) hiD).eqTrans one)))

/-- `deg Φ_d ≥ 1` for every `d ≥ 1`. -/
theorem phi_degree_positive (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (cyclotomicDegree d) :=
  le_congr (.eqRefl _) (CyclotomicExactDegree.cyclotomic_degree_phi d hd).eqSymm
    (lt_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hd)).eqSymm
      (zero_lt_succ _))

/-- The computed lists are nonempty. -/
theorem phi_positive (d : PTm n) :
    Γ ⊢[PRAAx] length (cyclotomicList d) ≐ succ (pred (length (cyclotomicList d))) :=
  Common.pos_of_one_le (CyclotomicProgramTable.cyclotomic_list_good d).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeValues
