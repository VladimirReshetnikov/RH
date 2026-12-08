import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicExactLevel
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-!
# The divisor product at a prime: `P_p = Φ_1 = X − 1`

Notation as in `CyclotomicExactDivides`: for a term `k`, `m = k+1`,
`P_m = divisorList k = divisorProduct (table k) m` is the product of the computed lists `Φ_d`
over `1 ≤ d < m`, `d ∣ m`, folded in the order `d = 1, 2, …, m−1` (`divisorStage (table k) m d`
after `d` steps); `divisorMonic k` is the monic Gaussian list of the rows of `P_m`.
`noDivisor p` is the second half of `Primes.prime p`: no `e` with `2 ≤ e < p` divides `p`.

Proved, for arbitrary terms:

* `stage_one`: the fold after one step (index `0` is skipped) is the constant list `1`;
* `phi_one`: the computed `Φ_1` is the list `1, −1` of `X − 1` (`binomialFull 0`);
* `stage_two`: for `k ≥ 1` the fold after two steps is `primeDivisor`, the rational product of
  the constant list `1` with `Φ_1` (index `1` divides every `m`);
* `stage_constant`: if no `e` with `2 ≤ e < m` divides `m`, the fold does not change from step two
  to step `m` (bounded quantifier-free induction on the step);
* `prime_divisor_list`: **for `m = k+1` with `k ≥ 1` and `noDivisor m`, `P_m = primeDivisor`**;
* `divisor_degree`, `prime_monic_entry`, `prime_monic_value`: then `deg P_m = 1`, and the monic
  list of `P_m` has the coefficients, hence the values, of `X − 1`
  (`GaussianRationalPowerMinusOne.polynomial 1`).

Nothing is assumed beyond the displayed hypotheses (`1 ≤ k` and `noDivisor (k+1)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicFactorPrimeDivisor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open RationalGaussianEmbedding (embed scalarZero scalarOne)
open RationalPolynomialProductGaussianEmbedding (product product_length product_lookup coefficient_succ
  coefficient_zero contribution_inside)
open CyclotomicRowsConstantBridge (monicList monic_list_length monic_list_lead sameEntries value_of_entries)
open CyclotomicProgramMonicLists (binomialFull binomial_full_lookup)
open CyclotomicProgramBinomialRows (binomialValue)
open CyclotomicProgramDivisorProduct (divisorStage divisorStep divisorStageF stage_zero stage_succ)
open CyclotomicProgramTable (table cyclotomicList table_entry)
open CyclotomicExactDivides (divisorList divisorDegree divisorMonic monic_entry_succ zero_case_list
  binomial_entry_value)
open CyclotomicExactQuotient (binomial_lead)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Primality without the lower bound -/

/-- No `e` with `2 ≤ e < p` divides `p` (the second half of `Primes.prime p`). -/
def noDivisor (p : PTm n) : Fm PTm n :=
  .all (le two (var 0) ⟶ lt (var 0) (Syn.shift p) ⟶ neg (dvd (var 0) (Syn.shift p)))

ipra_subst noDivisor [Syn.subst_shift, Syn.shift_subst]

theorem no_divisor_of_prime (p : PTm n) (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] noDivisor p :=
  hp.andE₂

theorem no_divisor_congr {p p' : PTm n} (h : Γ ⊢[PRAAx] p ≐ p') (hp : Γ ⊢[PRAAx] noDivisor p) :
    Γ ⊢[PRAAx] noDivisor p' := by
  have out := Prf.eqSubst (Γ := Γ) (noDivisor (var 0) : Fm PTm 1) ![p] ![p']
    (fun i => by fin_cases i; exact h) (by simpa using hp)
  simpa using out

theorem no_divisor_at (p e : PTm n) (h : Γ ⊢[PRAAx] noDivisor p) (h2 : Γ ⊢[PRAAx] le two e)
    (hlt : Γ ⊢[PRAAx] lt e p) : Γ ⊢[PRAAx] neg (dvd e p) := by
  have rule : Γ ⊢[PRAAx] le two e ⟶ lt e p ⟶ neg (dvd e p) := by
    simpa [noDivisor] using h.allE e
  exact .impE (.impE rule h2) hlt

/-- A non-divisor leaves a positive remainder. -/
theorem remainder_sign (m e : PTm n) (h : Γ ⊢[PRAAx] neg (dvd e m)) :
    Γ ⊢[PRAAx] Signum.sg (rem m e) ≐ one :=
  .orE (zero_or_succ (rem m e)) (.botE _ (.impE h.wk Prf.hyp0))
    ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _))

theorem rem_one (m : PTm n) : Γ ⊢[PRAAx] rem m (succ zero) ≐ zero :=
  dvd_of_eq (d' := zero) (w := m) (by ipra_ring)

/-! ### The first two steps of the fold -/

/-- A step at a positive index that does not divide `m` keeps the product. -/
theorem step_keep (T m e A : PTm n) (he : Γ ⊢[PRAAx] Signum.sg e ≐ one)
    (hr : Γ ⊢[PRAAx] Signum.sg (rem m e) ≐ one) : Γ ⊢[PRAAx] divisorStep T m e A ≐ A :=
  (RationalArithmetic.select_one _ _ _ he).eqTrans (RationalArithmetic.select_one _ _ _ hr)

theorem stage_one (T m : PTm n) : Γ ⊢[PRAAx] divisorStage T m (succ zero) ≐ singleton scalarOne :=
  (stage_succ T m zero).eqTrans ((RationalArithmetic.select_zero _ _ _ Signum.sg_zero).eqTrans
    (stage_zero T m))

/-- **`Φ_1 = X − 1`**: the computed list of index one is `1, −1`. -/
theorem phi_one : Γ ⊢[PRAAx] cyclotomicList (succ (zero : PTm n)) ≐ binomialFull zero :=
  zero_case_list zero ((congrPred ((congrFst (stage_one (table zero) (succ zero))).eqTrans
    (singleton_length _))).eqTrans (pred_succ zero))

/-- The rational product `1 · Φ_1`. -/
def primeDivisor : PTm n := product (singleton scalarOne) (binomialFull zero) zero (succ zero)

ipra_subst primeDivisor

theorem stage_two (k m : PTm n) (hk : Γ ⊢[PRAAx] le (succ zero) k) :
    Γ ⊢[PRAAx] divisorStage (table k) m (succ (succ zero)) ≐ primeDivisor := by
  let T := table k
  let A := divisorStage T m (succ zero)
  have h1 : Γ ⊢[PRAAx] A ≐ singleton scalarOne := stage_one T m
  have h2 : Γ ⊢[PRAAx] entry T (succ zero) ≐ binomialFull zero :=
    (table_entry k (succ zero) hk).eqTrans phi_one
  have h3 : Γ ⊢[PRAAx] pred (length A) ≐ zero :=
    (congrPred ((congrFst h1).eqTrans (singleton_length _))).eqTrans (pred_succ zero)
  have h4 : Γ ⊢[PRAAx] pred (length (entry T (succ zero))) ≐ succ zero :=
    (congrPred ((congrFst h2).eqTrans (sequence_length _ _ _))).eqTrans (pred_succ _)
  have prod : Γ ⊢[PRAAx] product A (entry T (succ zero)) (pred (length A))
      (pred (length (entry T (succ zero)))) ≐
        product (singleton scalarOne) (binomialFull zero) zero (succ zero) := by
    ipra_congr (product (var 0) (var 1) (var 2) (var 3) : PTm 4) with [h1, h2, h3, h4]
  exact (stage_succ T m (succ zero)).eqTrans ((RationalArithmetic.select_one _ _ _ (Signum.sg_succ _)).eqTrans
    ((RationalArithmetic.select_zero _ _ _ ((Common.congrSg (rem_one m)).eqTrans Signum.sg_zero)).eqTrans prod))

/-! ### The fold does not move after step two -/

/-- The invariant: up to step `m`, the fold equals the fold after two steps. -/
def stageLaw (T m j : PTm n) : Fm PTm n :=
  le (succ (succ j)) m ⟶ divisorStage T m (succ (succ j)) ≐ divisorStage T m (succ (succ zero))

ipra_subst stageLaw

theorem stage_law_step (T m j : PTm n) (hnd : Γ ⊢[PRAAx] noDivisor m)
    (ih : Γ ⊢[PRAAx] stageLaw T m j) : Γ ⊢[PRAAx] stageLaw T m (succ j) := by
  refine .impI ?_
  let Δ := le (succ (succ (succ j))) m :: Γ
  let e := succ (succ j)
  have below : Δ ⊢[PRAAx] le e m := le_trans (le_succ_self _) Prf.hyp0
  have prev : Δ ⊢[PRAAx] divisorStage T m e ≐ divisorStage T m (succ (succ zero)) := .impE ih.wk below
  have hlt : Δ ⊢[PRAAx] lt e m := Prf.hyp0
  have h2 : Δ ⊢[PRAAx] le two e := Order.succ_le_succ (Order.succ_le_succ (zero_le j))
  have nd : Δ ⊢[PRAAx] neg (dvd e m) := no_divisor_at m e hnd.wk h2 hlt
  have keep : Δ ⊢[PRAAx] divisorStep T m e (divisorStage T m e) ≐ divisorStage T m e :=
    step_keep T m e _ (Signum.sg_succ _) (remainder_sign m e nd)
  exact (stage_succ T m e).eqTrans (keep.eqTrans prev)

/-- **The fold is constant from step two to step `m`** when `m` has no divisor in `[2, m)`. -/
theorem stage_constant (T m j : PTm n) (hnd : Γ ⊢[PRAAx] noDivisor m)
    (hj : Γ ⊢[PRAAx] le (succ (succ j)) m) :
    Γ ⊢[PRAAx] divisorStage T m (succ (succ j)) ≐ divisorStage T m (succ (succ zero)) := by
  have ts : Γ.map Fm.shift ⊢[PRAAx] noDivisor (Syn.shift m) := by
    simpa only [Fm.shift, subst_noDivisor, Syn.shift] using hnd.shift
  have all : Γ ⊢[PRAAx] .all (stageLaw (Syn.shift T) (Syn.shift m) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_stageLaw]
    · exact .impI (.eqRefl _)
    · exact stage_law_step (Γ := stageLaw (Syn.shift T) (Syn.shift m) (var 0) :: Γ.map Fm.shift)
        (Syn.shift T) (Syn.shift m) (var 0) ts.wk Prf.hyp0
  have rule : Γ ⊢[PRAAx] stageLaw T m j := by
    ipra_simpa_inst [subst_stageLaw] using all.allE j
  exact .impE rule hj

/-! ### The divisor product at a prime -/

/-- **`P_(k+1) = 1·Φ_1`** when `k ≥ 1` and no `e` with `2 ≤ e ≤ k` divides `k+1`. -/
theorem prime_divisor_list (k : PTm n) (hk : Γ ⊢[PRAAx] le (succ zero) k)
    (hnd : Γ ⊢[PRAAx] noDivisor (succ k)) : Γ ⊢[PRAAx] divisorList k ≐ primeDivisor := by
  have kp : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.pos_of_one_le hk
  have hj : Γ ⊢[PRAAx] le (succ (succ (pred k))) (succ k) :=
    le_congr (congrSucc kp) (.eqRefl _) (le_refl _)
  exact (congrAp2 divisorStageF (congrSucc kp) (.eqRefl _)).eqTrans
    ((stage_constant (table k) (succ k) (pred k) hnd hj).eqTrans (stage_two k (succ k) hk))

theorem prime_divisor_length : Γ ⊢[PRAAx] length (primeDivisor : PTm n) ≐ succ (succ zero) :=
  (product_length _ _ _ _).eqTrans (congrSucc (zero_add _))

/-- The coefficient of `X^0` in `1·Φ_1` is `−1`, the coefficient of `X − 1`. -/
theorem prime_divisor_entry :
    Γ ⊢[PRAAx] embed (entry (primeDivisor : PTm n) (succ zero)) ≐ embed (binomialValue zero (succ zero)) := by
  let P : PTm n := singleton scalarOne
  let Q : PTm n := binomialFull zero
  let M : PTm n := succ zero
  have hk : Γ ⊢[PRAAx] le (succ zero) (zero + M) := le_congr (.eqRefl _) (zero_add _).eqSymm (le_refl _)
  have look := product_lookup P Q zero M (succ zero) hk
  have split := coefficient_succ (Γ := Γ) P Q M zero (succ zero)
  have first := coefficient_zero (Γ := Γ) P Q M (succ zero)
  have inside := contribution_inside (Γ := Γ) P Q M (succ zero) zero (zero_le _)
  have place : Γ ⊢[PRAAx] lt (monus (succ zero) zero) (succ M) :=
    lt_congr (monus_zero _).eqSymm (.eqRefl _) (le_refl _)
  have pad : Γ ⊢[PRAAx] RationalPolynomialBuffersGaussianEmbedding.padded Q (succ M) (monus (succ zero) zero) ≐
      binomialValue zero (succ zero) :=
    (RationalPolynomialBuffersGaussianEmbedding.padded_inside Q (succ M) _ place).eqTrans
      ((entry_congr (.eqRefl _) (monus_zero _)).eqTrans (binomial_full_lookup zero (succ zero) (le_refl _)))
  have lead : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone :=
    (RationalGaussianEmbedding.embed_congr (singleton_lookup _)).eqTrans RationalGaussianEmbedding.embed_one
  have prodE : Γ ⊢[PRAAx] embed (RationalArithmetic.multiply (entry P zero)
      (RationalPolynomialBuffersGaussianEmbedding.padded Q (succ M) (monus (succ zero) zero))) ≐
        embed (binomialValue zero (succ zero)) :=
    (RationalGaussianEmbedding.embed_multiply _ _).eqTrans
      ((qmul_congr lead (RationalGaussianEmbedding.embed_congr pad)).eqTrans
        ((GaussianRationalFiniteProduct.raw_one_left _).eqTrans
          (GaussianTranslatedNonconstant.recode_eq _ (RationalGaussianEmbedding.embed_canonical _))))
  have sumE : Γ ⊢[PRAAx] embed (RationalArithmetic.add
      (RationalPolynomialProductGaussianEmbedding.coefficient P Q M zero (succ zero))
      (RationalPolynomialProductGaussianEmbedding.contribution P Q M (succ zero) zero)) ≐
        embed (binomialValue zero (succ zero)) :=
    (RationalGaussianEmbedding.embed_add _ _).eqTrans
      ((qadd_congr ((RationalGaussianEmbedding.embed_congr first).eqTrans RationalGaussianEmbedding.embed_zero)
        ((RationalGaussianEmbedding.embed_congr inside).eqTrans prodE)).eqTrans
          (GaussianRationalSyntheticDivision.qzero_add _ (RationalGaussianEmbedding.embed_canonical _)))
  exact (RationalGaussianEmbedding.embed_congr (look.eqTrans split)).eqTrans sumE

/-- `deg P_(k+1) = 1` at a prime. -/
theorem divisor_degree (k : PTm n) (hL : Γ ⊢[PRAAx] divisorList k ≐ primeDivisor) :
    Γ ⊢[PRAAx] divisorDegree k ≐ succ zero :=
  (congrPred ((congrFst hL).eqTrans prime_divisor_length)).eqTrans (pred_succ _)

/-- The monic list of `P_(k+1) = 1·Φ_1` has the coefficients of `X − 1`. -/
theorem prime_monic_entry (k i : PTm n) (hL : Γ ⊢[PRAAx] divisorList k ≐ primeDivisor)
    (hi : Γ ⊢[PRAAx] lt i (succ (succ zero))) :
    Γ ⊢[PRAAx] entry (divisorMonic k) i ≐ entry (binomial (succ zero)) i := by
  refine .orE (lt_or_le i (succ zero)) ?_ ?_
  · have i0 : lt i (succ zero) :: Γ ⊢[PRAAx] i ≐ zero :=
      le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0) (zero_le _)
    exact (entry_congr (.eqRefl _) i0).eqTrans ((monic_list_lead _ _).eqTrans
      ((binomial_lead zero).eqSymm.eqTrans (entry_congr (.eqRefl _) i0.eqSymm)))
  · let Δ := le (succ zero) i :: Γ
    have i1 : Δ ⊢[PRAAx] i ≐ succ zero :=
      le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hi.wk) Prf.hyp0
    have hr : Δ ⊢[PRAAx] lt zero (pred (length (divisorList k))) :=
      lt_congr (.eqRefl _) (divisor_degree k hL.wk).eqSymm (le_refl _)
    have tail : Δ ⊢[PRAAx] entry (divisorMonic k) (succ zero) ≐ embed (entry (divisorList k) (succ zero)) :=
      monic_entry_succ (divisorList k) zero hr
    have value : Δ ⊢[PRAAx] embed (entry (divisorList k) (succ zero)) ≐ embed (binomialValue zero (succ zero)) :=
      (RationalGaussianEmbedding.embed_congr (entry_congr hL.wk (.eqRefl _))).eqTrans prime_divisor_entry
    have bin : Δ ⊢[PRAAx] entry (binomial (succ zero)) (succ zero) ≐ embed (binomialValue zero (succ zero)) :=
      binomial_entry_value zero (succ zero) (le_refl _)
    exact (entry_congr (.eqRefl _) i1).eqTrans ((tail.eqTrans (value.eqTrans bin.eqSymm)).eqTrans
      (entry_congr (.eqRefl _) i1.eqSymm))

/-- **At a prime, the monic list of `P_(k+1)` has the values of `X − 1`.** -/
theorem prime_monic_value (k z : PTm n) (hL : Γ ⊢[PRAAx] divisorList k ≐ primeDivisor) :
    Γ ⊢[PRAAx] evaluate (divisorMonic k) z ≐ evaluate (binomial (succ zero)) z := by
  have same : Γ ⊢[PRAAx] sameEntries (divisorMonic k) (binomial (succ zero)) (succ (succ zero)) := by
    unfold sameEntries
    ipra_enter [hi] with [hL] using [GaussianRationalPowerMinusOne.subst_polynomial, subst_primeDivisor]
    exact prime_monic_entry _ _ hL hi
  exact value_of_entries _ _ (succ (succ zero)) z
    ((monic_list_length _ _).eqTrans (congrSucc (divisor_degree k hL)))
    (GaussianRationalPowerMinusOne.polynomial_length _) same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicFactorPrimeDivisor
