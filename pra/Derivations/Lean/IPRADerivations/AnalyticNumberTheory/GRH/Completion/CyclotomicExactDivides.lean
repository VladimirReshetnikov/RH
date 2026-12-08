import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicExactQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicExactDegree

/-!
# Exactness of the cyclotomic division gives `Φ_(k+1) ∣ X^(k+1) − 1`

Notation as in `CyclotomicProgramTable`: `Φ_m = cyclotomicList m` is computed as the quotient of
`X^m − 1` by `P_m = divisorProduct (table (m−1)) m = ∏_{d ∣ m, d < m} Φ_d`, through the monic
polynomial `M_m` of the rows `tailRows P_m` (`cyclotomicStep`). Here, for a term `k`:

* `divisorList k = P_(k+1)`, `divisorDegree k = D = deg P_(k+1)`,
  `divisorMonic k = M_(k+1)` (the monic Gaussian list of the rows of `P_(k+1)`);
* `cyclotomicMonic k = W`, the monic Gaussian list of the rows of `Φ_(k+1)`, of degree
  `e = cyclotomicDegree (k+1)`; this is the list in the `divides` hypothesis of the final level;
* `exactAt k`: **the division of `X^(k+1) − 1` by `M_(k+1)` leaves remainder zero**
  (`zeroRemainder (divisorMonic k) D k`);
* `cyclotomicExact N`: `exactAt k` for every `k < N`, i.e. exactness at every `m = k+1 ≤ N`.

Proved, for arbitrary terms:

* `zero_case`: if `D = 0` (then `Φ_(k+1) = X^(k+1) − 1`), `W` divides `X^(k+1) − 1`;
* `positive_value`: if `D ≥ 1` and `exactAt k`, the computed Gaussian quotient `V` of
  `X^(k+1) − 1` by `M_(k+1)` has the values of `W` (`V` is `W` behind `D+1` zero coefficients:
  `CyclotomicExactQuotient` for the zeros and the leading one, `CyclotomicProgramCofactor`
  and the strip of `cyclotomicStep` for the other coefficients);
* `cyclotomic_divides`: **from `exactAt k` and `1 ≤ e`, `zeroRemainder W e k`**, i.e.
  `Φ_(k+1) ∣ X^(k+1) − 1` (`X^(k+1) − 1 = W·M_(k+1)` at every point, then
  `CyclotomicExactRemainder.zero_remainder_of_factor`);
* `divides_of_exact`: the same from `cyclotomicExact N` for `k < N`.

The hypothesis `1 ≤ e` excludes a constant `Φ_(k+1)`; it holds for `k+1 ≥ 1` since `e = φ(k+1)`
(`CyclotomicExactDegree.cyclotomic_degree_phi`). Not proved here: `exactAt k` itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactDivides

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_leading pad_tail pad_evaluation)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup singleton_evaluation)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length zeroRemainder power_product_evaluation)
open RationalGaussianEmbedding (embed)
open CyclotomicRowsConstantBridge (monicList monic_list_length monic_list_lead sameEntries value_of_entries
  rowList)
open CyclotomicProgramBinomialRows (binomialValue)
open CyclotomicProgramMonicLists (tailRows tail_row_lookup tail_rows_length tail_rows_shape binomialFull
  binomial_full_lookup cyclotomicStep strip strip_lookup keptIndex quotientDigits)
open CyclotomicProgramCofactor (cofactorProgram program_entry_match)
open CyclotomicProgramDivisorProduct (divisorProduct)
open CyclotomicProgramTable (table cyclotomicList cyclotomicDegree cyclotomicRow cyclotomic_list_succ)
open CyclotomicExactRemainder (zero_remainder_of_factor)
open CyclotomicExactQuotient (binomial_lead quotient_entry_zero quotient_entry_lead)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The data at `m = k+1` -/

/-- `P_(k+1)`: the product of the computed `Φ_d` over the proper divisors `d` of `k+1`. -/
def divisorList (k : PTm n) : PTm n := divisorProduct (table k) (succ k)
/-- `D = deg P_(k+1)`. -/
def divisorDegree (k : PTm n) : PTm n := pred (length (divisorList k))
/-- `M_(k+1)`: the monic Gaussian list of the rows of `P_(k+1)`. -/
def divisorMonic (k : PTm n) : PTm n := monicList (tailRows (divisorList k)) (divisorDegree k)
/-- `W`: the monic Gaussian list of the rows of `Φ_(k+1)`. -/
def cyclotomicMonic (k : PTm n) : PTm n := monicList (cyclotomicRow (succ k)) (cyclotomicDegree (succ k))
/-- `V`: the computed Gaussian quotient of `X^(k+1) − 1` by `M_(k+1)`. -/
def exactQuotient (k : PTm n) : PTm n := cofactor (divisorMonic k) (divisorDegree k) k
/-- `W` behind `D+1` zero coefficients. -/
def paddedMonic (k : PTm n) : PTm n := leftPad (cyclotomicMonic k) (succ (divisorDegree k))

/-- **Exactness at `m = k+1`.** The monic division of `X^(k+1) − 1` by `P_(k+1)` is exact. -/
def exactAt (k : PTm n) : Fm PTm n := zeroRemainder (divisorMonic k) (divisorDegree k) k

/-- **Exactness up to `N`.** Every division `X^m − 1` by `P_m` with `1 ≤ m ≤ N` is exact. -/
def cyclotomicExact (N : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶ exactAt (var 0))

ipra_subst divisorList
ipra_subst divisorDegree
ipra_subst divisorMonic
ipra_subst cyclotomicMonic
ipra_subst exactQuotient
ipra_subst paddedMonic
ipra_subst exactAt
ipra_subst cyclotomicExact [Syn.subst_shift, Syn.shift_subst]

theorem exact_at_of (N k : PTm n) (h : Γ ⊢[PRAAx] cyclotomicExact N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] exactAt k := by
  have rule : Γ ⊢[PRAAx] lt k N ⟶ exactAt k := by
    simpa [cyclotomicExact] using h.allE k
  exact .impE rule hk

/-! ### Degrees -/

theorem degree_step (k : PTm n) :
    Γ ⊢[PRAAx] cyclotomicDegree (succ k) ≐ monus (succ k) (divisorDegree k) :=
  CyclotomicExactDegree.cyclotomic_degree_succ k

theorem divisor_room (k : PTm n) (he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] le (succ (divisorDegree k)) (succ k) := by
  refine .orE (lt_or_le (divisorDegree k) (succ k)) Prf.hyp0 ?_
  have e0 : le (succ k) (divisorDegree k) :: Γ ⊢[PRAAx] cyclotomicDegree (succ k) ≐ zero :=
    (degree_step k).eqTrans Prf.hyp0
  exact lt_zero_absurd _ (lt_congr (.eqRefl _) e0 he.wk)

theorem degree_sum (k : PTm n) (he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] succ k ≐ divisorDegree k + cyclotomicDegree (succ k) :=
  (eq_add_of_le (le_trans (le_succ_self _) (divisor_room k he))).eqTrans
    (congrAdd (.eqRefl _) (degree_step k).eqSymm)

/-- `W_(r+1)` is the embedded coefficient `C_(r+1)` of the list `C`. -/
theorem monic_entry_succ (C r : PTm n) (hr : Γ ⊢[PRAAx] lt r (pred (length C))) :
    Γ ⊢[PRAAx] entry (monicList (tailRows C) (pred (length C))) (succ r) ≐ embed (entry C (succ r)) :=
  (GaussianPolynomialMonicCompanion.monic_tail _ _ _ r hr).eqTrans
    ((CyclotomicRowsEulerRows.single_row_value (tailRows C) (pred (length C)) r _ hr).eqTrans
      (RationalGaussianEmbedding.embed_congr ((entry_congr (tail_row_lookup C r hr) (.eqRefl _)).eqTrans
        (singleton_lookup _))))

/-! ### The case `D = 0` -/

theorem binomial_entry_value (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ k))) :
    Γ ⊢[PRAAx] entry (binomial (succ k)) i ≐ embed (binomialValue k i) :=
  (CyclotomicProgramBinomialRows.binomial_entry_match k i hi).eqSymm.eqTrans
    ((CyclotomicProgramBinomialRows.row_list_entry _ _ _ hi).eqTrans
      (RationalGaussianEmbedding.embed_congr (CyclotomicProgramBinomialRows.binomial_entry k i hi)))

theorem zero_case_list (k : PTm n) (hD0 : Γ ⊢[PRAAx] divisorDegree k ≐ zero) :
    Γ ⊢[PRAAx] cyclotomicList (succ k) ≐ binomialFull k :=
  (cyclotomic_list_succ k).eqTrans
    (RationalArithmetic.select_zero _ _ _ ((Common.congrSg hD0).eqTrans Signum.sg_zero))

theorem zero_case_degree (k : PTm n) (hD0 : Γ ⊢[PRAAx] divisorDegree k ≐ zero) :
    Γ ⊢[PRAAx] cyclotomicDegree (succ k) ≐ succ k :=
  (degree_step k).eqTrans ((congrMonus (.eqRefl _) hD0).eqTrans (monus_zero _))

theorem zero_case_entry (k i : PTm n) (hD0 : Γ ⊢[PRAAx] divisorDegree k ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i (succ (succ k))) :
    Γ ⊢[PRAAx] entry (cyclotomicMonic k) i ≐ entry (binomial (succ k)) i := by
  refine .orE (zero_or_succ i) ?_ ?_
  · exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans ((monic_list_lead _ _).eqTrans
      ((binomial_lead k).eqSymm.eqTrans (entry_congr (.eqRefl _) Prf.hyp0.eqSymm)))
  · let Δ := (i ≐ succ (pred i)) :: Γ
    have hi' : Δ ⊢[PRAAx] lt (succ (pred i)) (succ (succ k)) := lt_congr Prf.hyp0 (.eqRefl _) hi.wk
    have hr : Δ ⊢[PRAAx] lt (pred i) (pred (length (cyclotomicList (succ k)))) :=
      lt_congr (.eqRefl _) (zero_case_degree k hD0.wk).eqSymm ((succ_monus_succ _ _).eqSymm.eqTrans hi')
    have tail : Δ ⊢[PRAAx] entry (cyclotomicMonic k) (succ (pred i)) ≐
        embed (entry (cyclotomicList (succ k)) (succ (pred i))) :=
      monic_entry_succ (cyclotomicList (succ k)) (pred i) hr
    exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans (tail.eqTrans
      ((RationalGaussianEmbedding.embed_congr ((entry_congr (zero_case_list k hD0.wk) (.eqRefl _)).eqTrans
        (binomial_full_lookup k _ hi'))).eqTrans
          ((binomial_entry_value k _ hi').eqSymm.eqTrans (entry_congr (.eqRefl _) Prf.hyp0.eqSymm))))

theorem zero_case_value (k z : PTm n) (hD0 : Γ ⊢[PRAAx] divisorDegree k ≐ zero) :
    Γ ⊢[PRAAx] evaluate (cyclotomicMonic k) z ≐ evaluate (binomial (succ k)) z := by
  have same : Γ ⊢[PRAAx] sameEntries (cyclotomicMonic k) (binomial (succ k)) (succ (succ k)) := by
    unfold sameEntries
    ipra_enter [hi] with [hD0] using [GaussianRationalPowerMinusOne.subst_polynomial]
    exact zero_case_entry _ _ hD0 hi
  exact value_of_entries _ _ (succ (succ k)) z
    ((monic_list_length _ _).eqTrans (congrSucc (zero_case_degree k hD0)))
    (GaussianRationalPowerMinusOne.polynomial_length _) same

theorem zero_case_factor (k z : PTm n) (hD0 : Γ ⊢[PRAAx] divisorDegree k ≐ zero) :
    Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐
      qmul (evaluate (cyclotomicMonic k) z) (evaluate (singleton qone) z) :=
  (zero_case_value k z hD0).eqSymm.eqTrans
    ((GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalHorner.horner_canonical _ _ _)).eqSymm.eqTrans
      (qmul_congr (.eqRefl _) ((singleton_evaluation qone z).eqTrans (recode_eq _ qone_canonical)).eqSymm))

/-- **The case `D = 0`.** `Φ_(k+1) = X^(k+1) − 1` divides `X^(k+1) − 1`. -/
theorem zero_case (k : PTm n) (hD0 : Γ ⊢[PRAAx] divisorDegree k ≐ zero)
    (he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] zeroRemainder (cyclotomicMonic k) (cyclotomicDegree (succ k)) k := by
  refine zero_remainder_of_factor (cyclotomicMonic k) (singleton qone) (cyclotomicDegree (succ k)) zero k he
    (monic_list_length _ _) (monic_list_lead _ _) (singleton_length _) ?_
  ipra_enter with [hD0]
    using [GaussianRationalPowerMinusOne.subst_polynomial, GaussianRationalSyntheticDivision.subst_qone]
  exact zero_case_factor (Syn.shift k) (var 0) hD0

/-! ### The case `D ≥ 1` -/

section Positive

variable (k : PTm n) (hExact : Γ ⊢[PRAAx] exactAt k)
  (he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ k)))
  (hDs : Γ ⊢[PRAAx] divisorDegree k ≐ succ (pred (divisorDegree k)))

include hDs in
theorem positive_list : Γ ⊢[PRAAx] cyclotomicList (succ k) ≐
    strip (quotientDigits (divisorList k) k) (divisorDegree k) k :=
  (cyclotomic_list_succ k).eqTrans
    (RationalArithmetic.select_one _ _ _ ((Common.congrSg hDs).eqTrans (Signum.sg_succ _)))

include hDs in
theorem positive_divisor : Γ ⊢[PRAAx] le one (divisorDegree k) :=
  lt_congr (.eqRefl _) hDs.eqSymm (zero_lt_succ _)

include he in
/-- `e + (D+1) = k+2`. -/
theorem shifted_sum : Γ ⊢[PRAAx] cyclotomicDegree (succ k) + succ (divisorDegree k) ≐ succ (succ k) :=
  (by ipra_ring : Γ ⊢[PRAAx] cyclotomicDegree (succ k) + succ (divisorDegree k) ≐
      succ (divisorDegree k + cyclotomicDegree (succ k))).eqTrans (congrSucc (degree_sum k he).eqSymm)

include he in
theorem kept_bound (r : PTm n) (hr : Γ ⊢[PRAAx] lt r (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] le (succ r + succ (divisorDegree k)) (succ (succ k)) :=
  le_congr (.eqRefl _) (shifted_sum k he) (add_le_add_right _ hr)

include he in
theorem kept_value (r : PTm n) (hr : Γ ⊢[PRAAx] lt r (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] keptIndex (divisorDegree k) k (succ r) ≐ succ r + succ (divisorDegree k) :=
  RationalArithmetic.select_zero _ _ _ ((Common.congrSg (kept_bound k he r hr)).eqTrans Signum.sg_zero)

include he hDs in
/-- The coefficient of `V` at place `(D+1) + (r+1)` is the embedded `Φ_(k+1)[r+1]`. -/
theorem positive_tail_entry (r : PTm n) (hr : Γ ⊢[PRAAx] lt r (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] entry (exactQuotient k) (succ r + succ (divisorDegree k)) ≐
      embed (entry (cyclotomicList (succ k)) (succ r)) := by
  let P := divisorList k
  let D := divisorDegree k
  let Q := quotientDigits P k
  let i := succ r + succ D
  have hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k))) := Order.lt_succ_of_le (kept_bound k he r hr)
  have hsr : Γ ⊢[PRAAx] lt (succ r) (succ (monus (succ k) D)) :=
    le_congr (.eqRefl _) (congrSucc (degree_step k)) (Order.succ_le_succ hr)
  have a : Γ ⊢[PRAAx] entry (cyclotomicList (succ k)) (succ r) ≐ entry (entry Q i) zero :=
    (entry_congr (positive_list k hDs) (.eqRefl _)).eqTrans ((strip_lookup Q D k (succ r) hsr).eqTrans
      (entry_congr (entry_congr (.eqRefl _) (kept_value k he r hr)) (.eqRefl _)))
  have d : Γ ⊢[PRAAx] entry (rowList Q (succ (succ (succ k)))) i ≐ embed (entry (entry Q i) zero) :=
    CyclotomicProgramBinomialRows.row_list_entry Q _ i hi
  have f : Γ ⊢[PRAAx] entry (rowList Q (succ (succ (succ k)))) i ≐ entry (exactQuotient k) i :=
    program_entry_match (tailRows P) D k i (positive_divisor k hDs) (tail_rows_length P) (tail_rows_shape P) hi
  exact f.eqSymm.eqTrans (d.eqTrans (RationalGaussianEmbedding.embed_congr a.eqSymm))

include hExact he hDs in
/-- **The exact quotient is `W` behind `D+1` zeros**, coefficient by coefficient. -/
theorem positive_entry (i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] entry (exactQuotient k) i ≐ entry (paddedMonic k) i := by
  let D := divisorDegree k
  let e := cyclotomicDegree (succ k)
  let W := cyclotomicMonic k
  have hD := positive_divisor k hDs
  have hM := monic_list_length (Γ := Γ) (tailRows (divisorList k)) D
  have lead := monic_list_lead (Γ := Γ) (tailRows (divisorList k)) D
  have room : Γ ⊢[PRAAx] le (succ D) (succ (succ k)) := le_trans (divisor_room k he) (le_succ_self _)
  refine .orE (lt_or_le i (succ D)) ?_ ?_
  · exact (quotient_entry_zero _ D k i hD.wk hM.wk lead.wk hExact.wk room.wk Prf.hyp0).eqTrans
      (pad_leading W (succ D) i Prf.hyp0).eqSymm
  · let Δ := le (succ D) i :: Γ
    let j := monus i (succ D)
    have hij : Δ ⊢[PRAAx] i ≐ succ D + j := eq_add_of_le Prf.hyp0
    have hj : Δ ⊢[PRAAx] lt j (succ e) := by
      have top : Δ ⊢[PRAAx] le (succ j + succ D) (succ e + succ D) :=
        le_congr ((congrSucc hij).eqTrans (by ipra_ring)) (congrSucc (shifted_sum k he.wk).eqSymm |>.eqTrans
          (by ipra_ring)) hi.wk
      exact le_of_add_le_add_right top
    have tailL : Δ ⊢[PRAAx] entry (paddedMonic k) (succ D + j) ≐ entry W j :=
      pad_tail W (succ D) j (lt_congr (.eqRefl _) (monic_list_length _ _).eqSymm hj)
    have padAt : Δ ⊢[PRAAx] entry (paddedMonic k) i ≐ entry W j :=
      (entry_congr (.eqRefl _) hij).eqTrans tailL
    refine .orE (zero_or_succ j) ?_ ?_
    · have at0 : (j ≐ zero) :: Δ ⊢[PRAAx] i ≐ succ D :=
        hij.wk.eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))
      exact (entry_congr (.eqRefl _) at0).eqTrans ((quotient_entry_lead _ D k hD.wk.wk hM.wk.wk lead.wk.wk
        hExact.wk.wk room.wk.wk).eqTrans ((monic_list_lead _ _).eqSymm.eqTrans
          ((entry_congr (.eqRefl _) Prf.hyp0.eqSymm).eqTrans padAt.wk.eqSymm)))
    · let Θ := (j ≐ succ (pred j)) :: Δ
      have hr : Θ ⊢[PRAAx] lt (pred j) e :=
        (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr Prf.hyp0 (.eqRefl _) hj.wk)
      have place : Θ ⊢[PRAAx] i ≐ succ (pred j) + succ D :=
        hij.wk.eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_comm _ _))
      have tail : Θ ⊢[PRAAx] entry W (succ (pred j)) ≐ embed (entry (cyclotomicList (succ k)) (succ (pred j))) :=
        monic_entry_succ (cyclotomicList (succ k)) (pred j) hr
      exact (entry_congr (.eqRefl _) place).eqTrans ((positive_tail_entry k he.wk.wk hDs.wk.wk (pred j) hr).eqTrans
        (tail.eqSymm.eqTrans ((entry_congr (.eqRefl _) Prf.hyp0.eqSymm).eqTrans padAt.wk.eqSymm)))

include hExact he hDs in
theorem positive_value (z : PTm n) :
    Γ ⊢[PRAAx] evaluate (exactQuotient k) z ≐ evaluate (cyclotomicMonic k) z := by
  have same : Γ ⊢[PRAAx] sameEntries (exactQuotient k) (paddedMonic k) (succ (succ (succ k))) := by
    unfold sameEntries
    ipra_enter [hi] with [hExact, he, hDs]
    exact positive_entry _ hExact he hDs _ hi
  have hL : Γ ⊢[PRAAx] length (paddedMonic k) ≐ succ (succ (succ k)) :=
    have ring : Γ ⊢[PRAAx] succ (divisorDegree k) + succ (cyclotomicDegree (succ k)) ≐
        succ (cyclotomicDegree (succ k) + succ (divisorDegree k)) := by ipra_ring
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) (monic_list_length _ _)).eqTrans
      (ring.eqTrans (congrSucc (shifted_sum k he))))
  exact (value_of_entries _ _ _ z (cofactor_length _ _ _) hL same).eqTrans (pad_evaluation _ _ _)

include hExact he hDs in
/-- **The factorization.** `X^(k+1) − 1 = W · M_(k+1)` at every point. -/
theorem positive_factor (z : PTm n) :
    Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐
      qmul (evaluate (cyclotomicMonic k) z) (evaluate (divisorMonic k) z) := by
  have hD := positive_divisor k hDs
  have hM := monic_list_length (Γ := Γ) (tailRows (divisorList k)) (divisorDegree k)
  have lead := monic_list_lead (Γ := Γ) (tailRows (divisorList k)) (divisorDegree k)
  exact (power_product_evaluation _ _ k z hD hM lead hExact).eqSymm.eqTrans
    ((GaussianRationalPolynomialProduct.product_evaluation _ _ _ _ z hM (cofactor_length _ _ _)).eqTrans
      ((qmul_congr (.eqRefl _) (positive_value k hExact he hDs z)).eqTrans
        (GaussianRationalPowerAlgebra.qmul_commutative _ _)))

include hExact he hDs in
/-- **The case `D ≥ 1`.** -/
theorem positive_case :
    Γ ⊢[PRAAx] zeroRemainder (cyclotomicMonic k) (cyclotomicDegree (succ k)) k := by
  refine zero_remainder_of_factor (cyclotomicMonic k) (divisorMonic k) (cyclotomicDegree (succ k))
    (divisorDegree k) k he (monic_list_length _ _) (monic_list_lead _ _) (monic_list_length _ _) ?_
  ipra_enter with [hExact, he, hDs] using [GaussianRationalPowerMinusOne.subst_polynomial]
  exact positive_factor (Syn.shift k) hExact he hDs (var 0)

end Positive

/-! ### Main theorems -/

/-- **Exactness gives divisibility.** If the division of `X^(k+1) − 1` by `P_(k+1)` is exact and
`deg Φ_(k+1) ≥ 1`, then the monic polynomial of the rows of `Φ_(k+1)` divides `X^(k+1) − 1`. -/
theorem cyclotomic_divides (k : PTm n) (hExact : Γ ⊢[PRAAx] exactAt k)
    (he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] zeroRemainder (monicList (cyclotomicRow (succ k)) (cyclotomicDegree (succ k)))
      (cyclotomicDegree (succ k)) k :=
  .orE (zero_or_succ (divisorDegree k)) (zero_case k Prf.hyp0 he.wk)
    (positive_case k hExact.wk he.wk Prf.hyp0)

/-- The same from `cyclotomicExact N`, at every `k < N`. -/
theorem divides_of_exact (N k : PTm n) (h : Γ ⊢[PRAAx] cyclotomicExact N) (hk : Γ ⊢[PRAAx] lt k N)
    (he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] zeroRemainder (monicList (cyclotomicRow (succ k)) (cyclotomicDegree (succ k)))
      (cyclotomicDegree (succ k)) k :=
  cyclotomic_divides k (exact_at_of N k h hk) he

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactDivides
