import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.NatPrimeEulerDominationBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SingleLabelSieve
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimeRank
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Foundations.GeneratedModels.RepeatedSelectionBounds

/-! # Unconditional Mertens upper bound on `ℕ` in embedded iPRA

Instantiates `SingleLabelSieve.productTable.single_bound` on the canonical
prime/size/multiplication tables over `ℕ` built from `PrimeRank.{pc, pk}`:

* `natPrimeTable := monus (PrimeRank.pk (succ (var 0))) two`
* `natSizeTable := succ (var 0)`
* `natMulTable := pred (PrimeRank.pk (succ (var 0)) * succ (var 1))`

Combined with `RepeatedSelectionBounds.repeats.upper` and
`ModelCompleteness.pra_of_models`, this proves unconditionally in pure
embedded iPRA (`Γ ⊢[PRAAx]`):

1. `weight natEulerTable natPrimeSelector N₀ z ≤ natMertensUpperConst · L · denominator natEulerTable N₀ z`
   for `1 ≤ L` and `2 + N₀ ≤ 2^L`, with `natMertensUpperConst := coefficient one one (num 3)`.
2. `PowerCleared.A M ≤ natMertensUpperConst · L · PowerCleared.Dn M` for `1 ≤ L`, `2 ≤ M ≤ 2^L`.
3. `PowerCleared.ProdP (2^t) ≤ natMertensUpperConst · (t + 1) · PowerCleared.DenE (2^t)` for all `t`.
4. Unconditional `up_H` at `m = one` on both `dyadicEulerSchedule` and `geomEulerSchedule`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted)
open DeterminantErrorSchedule (exponent)
open GeneratedModels (theory of_derivation mem_imp_iff)
open GeneratedModels.TermHull (bounded_iff)
open HarmonicUpper.Division (productStep multiple)
open ModelCompleteness (PRAModel pra_of_models)
open NaturalHistogram (hits count count_sum indicator_at delta_at)
open PrimeRank (pc pk pc_zero pc_prime pc_mono pk_spec pk_rank pk_pc_le pk_of_prime)
open Primes (prime lpf lpf_prime lpf_dvd)
open RationalPermutationSum (permutes_identity)
open Valuation (prime_congr isP_of_prime prime_of_isP)
open WeightedSelection (base denominator weight selected repeats)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Local order helpers
-- ============================================================================

private theorem le_of_eq_np {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl a) h (le_refl a)

private theorem le_of_succ_le_succ_np {a b : PTm n} (h : Γ ⊢[PRAAx] le (succ a) (succ b)) :
    Γ ⊢[PRAAx] le a b :=
  (succ_monus_succ a b).eqSymm.eqTrans h

private theorem pred_le_self_np (a : PTm n) : Γ ⊢[PRAAx] le (pred a) a :=
  .orE (zero_or_succ a)
    (le_congr ((congrPred Prf.hyp0).eqTrans pred_zero).eqSymm Prf.hyp0.eqSymm (le_refl zero))
    (le_congr ((congrPred Prf.hyp0).eqTrans (pred_succ _)).eqSymm Prf.hyp0.eqSymm (le_succ_self _))

private theorem two_mul_eq_add_self_np (m : PTm n) : Γ ⊢[PRAAx] two * m ≐ m + m := by ipra_ring

private theorem pk_le_pk {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (pk a) (pk b) :=
  PrimeRank.pk_le_of (le_trans h (pk_spec b).andE₂)

private theorem congrPk {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] pk a ≐ pk b :=
  le_antisymm (pk_le_pk (le_of_eq_np h)) (pk_le_pk (le_of_eq_np h.eqSymm))

-- ============================================================================
-- Section 1: Concrete prime, size, and multiplication tables on `ℕ`
-- ============================================================================

/-- Explicit universal constant `coefficient 1 1 3 = 288` for the Mertens upper bound on `ℕ`. -/
def natMertensUpperConst {n : ℕ} : PTm n := coefficient one one (num 3)

theorem natMertensUpperConst_ge_one : Γ ⊢[PRAAx] le one (natMertensUpperConst : PTm n) := by
  unfold natMertensUpperConst coefficient
  have h1 : Γ ⊢[PRAAx] le one (pw two (one * one)) := pw_one_le Common.one_le_two _
  have h2 : Γ ⊢[PRAAx] le one (pw two one) := pw_one_le Common.one_le_two _
  have h3 : Γ ⊢[PRAAx] le one (pw (one * num 3) one) :=
    pw_one_le (Common.one_le_mul _ _ (le_refl one) (by ipra_le!)) _
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two h1) h2)
      (by ipra_le!))
    h3

/-- Table of primes shifted by `2`: row `t` holds `p_{t+1} - 2`. -/
def natPrimeTable : PTm 2 := monus (pk (succ (var 0))) two

/-- Table of sizes: row `l` holds `l + 1`. -/
def natSizeTable : PTm 2 := succ (var 0)

/-- Multiplication table shifted by `1`: `(t, l) ↦ p_{t+1} · (l + 1) - 1`. -/
def natMulTable : PTm 3 := pred (pk (succ (var 0)) * succ (var 1))

private theorem subst_pk_gen {m : ℕ} (σ : Fin n → PTm m) (k : PTm n) :
    Syn.subst σ (pk k) = pk (Syn.subst σ k) := by
  simp only [pk, BoundedReflection.wit, BoundedReflection.nB,
    PTm.subst_succ, PrimeRank.E, PrimeRank.geB, PrimeRank.stepE,
    subst_ap2, ConciseIPRA.PTm.subst_zero]

theorem natPrimeTable_at (t y : PTm n) :
    inst2 natPrimeTable t y = monus (pk (succ t)) two := by
  simp only [inst2, natPrimeTable, PTm.subst_monus, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, subst_pk_gen]

theorem natSizeTable_at (l y : PTm n) : inst2 natSizeTable l y = succ l := by
  simp only [inst2, natSizeTable, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero]

theorem natMulTable_at (t l y : PTm n) :
    inst3 natMulTable t l y = pred (pk (succ t) * succ l) := by
  simp only [inst3, natMulTable, PTm.subst_pred, PTm.subst_mul, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_pk_gen]

private theorem two_add_monus_two {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] succ (succ (monus p two)) ≐ p :=
  (prime_eq_succ_succ hp).eqSymm

theorem succ_succ_natPrimeTable (t y : PTm n) :
    Γ ⊢[PRAAx] succ (succ (inst2 natPrimeTable t y)) ≐ pk (succ t) := by
  rw [natPrimeTable_at]
  exact two_add_monus_two (pk_rank t).andE₂

private theorem pk_strict_mono {t₁ t₂ : PTm n} (h : Γ ⊢[PRAAx] lt t₁ t₂) :
    Γ ⊢[PRAAx] lt (pk (succ t₁)) (pk (succ t₂)) := by
  refine .orE (lt_or_le (pk (succ t₁)) (pk (succ t₂))) Prf.hyp0 ?_
  have hpc : (le (pk (succ t₂)) (pk (succ t₁)) :: Γ) ⊢[PRAAx] le (succ t₂) (succ t₁) :=
    le_congr (pk_rank t₂).andE₁ (pk_rank t₁).andE₁ (pc_mono Prf.hyp0)
  exact le_lt_absurd _ hpc (Order.succ_le_succ h.wk)

theorem natPrimeTable_strict {t₁ t₂ : PTm n} (y : PTm n) (h : Γ ⊢[PRAAx] lt t₁ t₂) :
    Γ ⊢[PRAAx] lt (inst2 natPrimeTable t₁ y) (inst2 natPrimeTable t₂ y) := by
  have hpk := pk_strict_mono h
  have e₁ : Γ ⊢[PRAAx] succ (succ (inst2 natPrimeTable t₁ y)) ≐ pk (succ t₁) :=
    succ_succ_natPrimeTable t₁ y
  have e₂ : Γ ⊢[PRAAx] succ (succ (inst2 natPrimeTable t₂ y)) ≐ pk (succ t₂) :=
    succ_succ_natPrimeTable t₂ y
  have hss : Γ ⊢[PRAAx] lt (succ (succ (inst2 natPrimeTable t₁ y)))
      (succ (succ (inst2 natPrimeTable t₂ y))) :=
    lt_congr e₁.eqSymm e₂.eqSymm hpk
  exact le_of_succ_le_succ_np (le_of_succ_le_succ_np hss)

private theorem natPrimeTable_inj {t₁ t₂ : PTm n} (y : PTm n)
    (heq : Γ ⊢[PRAAx] inst2 natPrimeTable t₁ y ≐ inst2 natPrimeTable t₂ y) :
    Γ ⊢[PRAAx] t₁ ≐ t₂ := by
  refine .orE (lt_or_le t₁ t₂) ?_ ?_
  · have hle : (lt t₁ t₂ :: Γ) ⊢[PRAAx] le (inst2 natPrimeTable t₂ y) (inst2 natPrimeTable t₁ y) :=
      le_of_eq_np heq.wk.eqSymm
    exact le_lt_absurd _ hle (natPrimeTable_strict y Prf.hyp0)
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ Prf.hyp0.eqSymm
    have hle : (lt t₂ t₁ :: le t₂ t₁ :: Γ) ⊢[PRAAx]
        le (inst2 natPrimeTable t₁ y) (inst2 natPrimeTable t₂ y) :=
      le_of_eq_np heq.wk.wk
    exact le_lt_absurd _ hle (natPrimeTable_strict y Prf.hyp0)

private theorem one_le_pc_of_prime {q : PTm n} (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] le one (pc q) := by
  have hq_pos : Γ ⊢[PRAAx] q ≐ succ (pred q) := prime_eq_succ_pred hq
  have hpc_eq : Γ ⊢[PRAAx] pc q ≐ succ (pc (pred q)) :=
    (PrimeRank.congrPc hq_pos).eqTrans (pc_prime (prime_congr hq_pos hq))
  exact le_congr (.eqRefl one) hpc_eq.eqSymm (Common.one_le_succ _)

private theorem succ_pred_of_pos {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] succ (pred a) ≐ a := (Common.pos_of_one_le h).eqSymm

private theorem one_le_mul_prime {t l : PTm n} :
    Γ ⊢[PRAAx] le one (pk (succ t) * succ l) :=
  Common.one_le_mul _ _ (le_trans Common.one_le_two (pk_rank t).andE₂.andE₁) (Common.one_le_succ l)

private theorem succ_pred_mul_prime (t l : PTm n) :
    Γ ⊢[PRAAx] succ (pred (pk (succ t) * succ l)) ≐ pk (succ t) * succ l :=
  succ_pred_of_pos one_le_mul_prime

private theorem le_quo_of_prime_mul {q k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hdiv : Γ ⊢[PRAAx] dvd q (succ k)) :
    Γ ⊢[PRAAx] le one (quo (succ k) q) ⋏ lt (pred (quo (succ k) q)) (succ k) := by
  let m := quo (succ k) q
  have hfac : Γ ⊢[PRAAx] succ k ≐ q * m := factor_of_dvd hdiv
  have hm_pos : Γ ⊢[PRAAx] le one m := by
    refine .orE (zero_or_succ m) ?_ (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _))
    have h0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] succ k ≐ zero :=
      hfac.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))
    exact succ_ne_zero' _ h0
  have h2m : Γ ⊢[PRAAx] le (two * m) (succ k) :=
    le_congr (.eqRefl _) hfac.eqSymm (mul_le_mul_right m hq)
  have hm_le_k : Γ ⊢[PRAAx] le m k := by
    have hadd : Γ ⊢[PRAAx] le (succ m) (two * m) :=
      le_congr (succ_eq_add_one m).eqSymm
        (two_mul_eq_add_self_np m).eqSymm
        (add_le_add_left m hm_pos)
    exact le_of_succ_le_succ_np (le_trans hadd h2m)
  exact .andI hm_pos
    (lt_of_lt_of_le (lt_congr (.eqRefl _) (succ_pred_of_pos hm_pos) (le_refl (succ (pred m))))
      (le_trans hm_le_k (le_succ_self k)))

private theorem natSizeTable_sorted {M : PRAModel} {x : M.V} (E : PTm 1) :
    sorted M x natSizeTable E := by
  intro i _
  rw [natSizeTable_at, natSizeTable_at]
  ipra_derive []
  exact Common.succ_le_succ (pred_le_self_np i)

-- ============================================================================
-- Section 2: Histogram multiplicity bound for injective families
-- ============================================================================

private theorem count_eq_one_of_inj_hit {M : PRAModel} {x : M.V} {g : PTm 2}
    {J y u i₀ : PTm 1}
    (hi₀ : lt i₀ J ∈ theory M x)
    (hhit : (inst2 g i₀ y ≐ u) ∈ theory M x)
    (hinj : ∀ i, lt i J ∈ theory M x → (inst2 g i y ≐ u) ∈ theory M x → (i ≐ i₀) ∈ theory M x) :
    (count g J y u ≐ one) ∈ theory M x := by
  have hall : Fm.all (lt (var 0) (Syn.shift J) ⟶
      (inst2 (rowB (hits g)) (var 0) (Syn.shift (pairT u y)) ≐
       inst2 (dB (succ (zero : PTm 2))) (var 0) (Syn.shift (pairT i₀ zero)))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ J).mpr ?_
    · exact trivial
    intro i hi
    simp only [Fm.subst_eq, subst_inst2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    by_cases heq : (i ≐ i₀) ∈ theory M x
    · have hgu : (inst2 g i y ≐ u) ∈ theory M x := by
        ipra_derive [heq, hhit]
        exact (congrInst2 g heq (.eqRefl y)).eqTrans hhit
      ipra_derive [heq, hgu]
      refine (indicator_at g u i y).eqTrans ?_
      refine (eqb_of_eq hgu).eqTrans ?_
      refine ((delta_at (succ (zero : PTm 2)) i₀ i zero).eqTrans ?_).eqSymm
      have h1 := show [i ≐ i₀, inst2 g i y ≐ u] ⊢[PRAAx]
          inst2 (succ (zero : PTm 2)) i zero ≐ one by
        simp only [inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        exact .eqRefl one
      exact (congrMul (eqb_of_eq heq.eqSymm) h1).eqTrans (one_mul one)
    · have hne : (inst2 g i y ≐ u) ∉ theory M x := fun h => heq (hinj i hi h)
      have hne1 : neg (inst2 g i y ≐ u) ∈ theory M x :=
        GeneratedModels.mem_neg_iff.mpr hne
      have hne2 : neg (i₀ ≐ i) ∈ theory M x :=
        GeneratedModels.mem_neg_iff.mpr (fun h => heq (by ipra_derive [h]; exact h.eqSymm))
      ipra_derive [hne1, hne2]
      refine (indicator_at g u i y).eqTrans ?_
      refine (eqb_of_ne hne1).eqTrans ?_
      refine ((delta_at (succ (zero : PTm 2)) i₀ i zero).eqTrans ?_).eqSymm
      exact (congrMul (eqb_of_ne hne2) (.eqRefl _)).eqTrans (zero_mul _)
  ipra_derive [hall, hi₀]
  have h1 := (count_sum g J y u).eqTrans (sum_congr_bounded _ _ _ _ _ hall)
  have h2 := sum_delta (succ (zero : PTm 2)) (x := zero) hi₀
  exact h1.eqTrans (h2.eqTrans (by
    simp only [inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact .eqRefl one))

private theorem count_eq_zero_of_miss {M : PRAModel} {x : M.V} {g : PTm 2}
    {J y u : PTm 1}
    (hmiss : ∀ i, lt i J ∈ theory M x → (inst2 g i y ≐ u) ∉ theory M x) :
    (count g J y u ≐ zero) ∈ theory M x := by
  have hall : Fm.all (lt (var 0) (Syn.shift J) ⟶
      (inst2 (rowB (hits g)) (var 0) (Syn.shift (pairT u y)) ≐ zero)) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ J).mpr ?_
    · exact trivial
    intro i hi
    simp only [Fm.subst_eq, subst_inst2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
    have hne : neg (inst2 g i y ≐ u) ∈ theory M x :=
      GeneratedModels.mem_neg_iff.mpr (hmiss i hi)
    ipra_derive [hne]
    exact (indicator_at g u i y).eqTrans (eqb_of_ne hne)
  ipra_derive [hall]
  exact (count_sum g J y u).eqTrans (sum_zero_of_bounded _ _ _ hall)

private theorem natPrimeTable_count_le_one {M : PRAModel} {x : M.V} (J y u : PTm 1) :
    le (count natPrimeTable J y u) one ∈ theory M x := by
  by_cases hex : ∃ i₀, lt i₀ J ∈ theory M x ∧ (inst2 natPrimeTable i₀ y ≐ u) ∈ theory M x
  · obtain ⟨i₀, hi₀, hhit⟩ := hex
    have h1 := count_eq_one_of_inj_hit hi₀ hhit (fun i _ hgi => by
      ipra_derive [hgi, hhit]
      exact natPrimeTable_inj y (hgi.eqTrans hhit.eqSymm))
    ipra_derive [h1]
    exact le_of_eq_np h1
  · have h0 := count_eq_zero_of_miss (g := natPrimeTable) (J := J) (y := y) (u := u)
      (fun i hi hgi => hex ⟨i, hi, hgi⟩)
    ipra_derive [h0]
    exact le_congr h0.eqSymm (.eqRefl one) (zero_le one)

-- ============================================================================
-- Section 3: `productTable` and `repeats` on `ℕ`
-- ============================================================================

private theorem natMultiple_iff {M : PRAModel} {x : M.V} {X i k : PTm 1}
    (hk : lt k (one * X) ∈ theory M x) :
    multiple M x natMulTable (one * X) i k ↔ dvd (pk (succ i)) (succ k) ∈ theory M x := by
  constructor
  · rintro ⟨l, _, heq⟩
    rw [natMulTable_at] at heq
    ipra_derive [heq]
    have hfac : _ ⊢[PRAAx] succ k ≐ pk (succ i) * succ l :=
      (congrSucc heq.eqSymm).eqTrans (succ_pred_mul_prime i l)
    exact dvd_of_multiple hfac
  · intro hdiv
    have hq_ge2 : le two (pk (succ i)) ∈ theory M x := by
      ipra_derive []; exact (pk_rank i).andE₂.andE₁
    have hquo : (le one (quo (succ k) (pk (succ i))) ⋏
        lt (pred (quo (succ k) (pk (succ i)))) (succ k)) ∈ theory M x := by
      ipra_derive [hq_ge2, hdiv]
      exact le_quo_of_prime_mul hq_ge2 hdiv
    have hm_pos := (GeneratedModels.mem_and_iff.mp hquo).1
    have hlt_k := (GeneratedModels.mem_and_iff.mp hquo).2
    refine ⟨pred (quo (succ k) (pk (succ i))), ?_, ?_⟩
    · ipra_derive [hlt_k, hk]
      have hpred_le_k : _ ⊢[PRAAx] le (pred (quo (succ k) (pk (succ i)))) k :=
        le_of_succ_le_succ_np hlt_k
      exact lt_of_le_of_lt hpred_le_k hk
    · rw [natMulTable_at]
      ipra_derive [hdiv, hm_pos]
      have hmul : _ ⊢[PRAAx] pk (succ i) * succ (pred (quo (succ k) (pk (succ i)))) ≐ succ k :=
        (congrMul (.eqRefl _) (succ_pred_of_pos hm_pos)).eqTrans (factor_of_dvd hdiv).eqSymm
      exact (congrPred hmul).eqTrans (pred_succ k)

/-- The canonical `ℕ` prime/size/multiplication tables satisfy
`MultiplicationEulerWeight.productTable` at rank `1` for any cutoff `X ≥ 1` with `J = π(X)`. -/
theorem natProductTable {M : PRAModel} {x : M.V} {N J X : PTm 1}
    (hX : le one X ∈ theory M x) (hJ : (J ≐ pc X) ∈ theory M x) :
    productTable M x natPrimeTable zero natSizeTable zero natMulTable
      N J one (one * X) (one * X) X zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact of_derivation .nil (le_refl (one * X))
  · intro _ j _ _
    simp only [inst3, ConciseIPRA.PTm.subst_zero]
    exact of_derivation .nil (Order.lt_succ_of_le (zero_le zero))
  · ipra_derive [hX]
    exact lt_congr (.eqRefl zero) (one_mul X).eqSymm hX
  · rw [natSizeTable_at]
    exact of_derivation .nil (.eqRefl one)
  · intro j hj
    simp only [inst3, ConciseIPRA.PTm.subst_zero]
    ipra_derive [hj]
    exact (Order.eq_zero_of_lt_one hj).eqSymm
  · intro l hl hne
    have hl_pos : le one l ∈ theory M x := by
      have hnot0 : neg (l ≐ zero) ∈ theory M x := GeneratedModels.mem_neg_iff.mpr hne
      ipra_derive [hnot0]
      exact .orE (zero_or_succ l)
        (.botE _ (.impE hnot0.wk Prf.hyp0))
        (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _))
    have hsucc_ge2 : (succ l ≐ succ (succ (pred l))) ∈ theory M x := by
      ipra_derive [hl_pos]; exact congrSucc (succ_pred_of_pos hl_pos).eqSymm
    let q := lpf (succ l)
    have hq_spec : (prime q ⋏ dvd q (succ l) ⋏ le q (succ l)) ∈ theory M x := by
      ipra_derive [hsucc_ge2]
      have hlpf_eq : _ ⊢[PRAAx] lpf (succ (succ (pred l))) ≐ lpf (succ l) :=
        congrSucc (congrSucc (congrAp2 (Search.muF Primes.lpfBody) hsucc_ge2.eqSymm hsucc_ge2.eqSymm))
      have hp := prime_congr hlpf_eq (lpf_prime (pred l))
      have hdv := dvd_congr hsucc_ge2.eqSymm (dvd_congr_left hlpf_eq (lpf_dvd (pred l)).andE₁)
      have hle := le_congr hlpf_eq hsucc_ge2.eqSymm (lpf_dvd (pred l)).andE₂
      exact .andI hp (.andI hdv hle)
    have hq_prime := (GeneratedModels.mem_and_iff.mp hq_spec).1
    have hq_dvd_le := GeneratedModels.mem_and_iff.mp (GeneratedModels.mem_and_iff.mp hq_spec).2
    have hq_dvd := hq_dvd_le.1
    have hq_le := hq_dvd_le.2
    let t := pred (pc q)
    have ht_lt : lt t J ∈ theory M x := by
      ipra_derive [hq_prime, hq_le, hl, hJ]
      have hl_X : _ ⊢[PRAAx] le (succ l) X := lt_congr (.eqRefl _) (one_mul X) hl
      have hpc_pos : _ ⊢[PRAAx] le one (pc q) := one_le_pc_of_prime hq_prime
      have hpc_le : _ ⊢[PRAAx] le (pc q) (pc X) := pc_mono (le_trans hq_le hl_X)
      exact lt_congr (.eqRefl _) hJ.eqSymm
        (le_congr (succ_pred_of_pos hpc_pos).eqSymm (.eqRefl _) hpc_le)
    have hpk_eq : (pk (succ t) ≐ q) ∈ theory M x := by
      ipra_derive [hq_prime]
      have hpc_pos : _ ⊢[PRAAx] le one (pc q) := one_le_pc_of_prime hq_prime
      exact (congrPk (succ_pred_of_pos hpc_pos)).eqTrans (pk_of_prime hq_prime)
    have hdvd_pk : dvd (pk (succ t)) (succ l) ∈ theory M x := by
      ipra_derive [hpk_eq, hq_dvd]
      exact dvd_congr_left hpk_eq.eqSymm hq_dvd
    exact ⟨t, ht_lt, (natMultiple_iff hl).mpr hdvd_pk⟩
  · intro t _
    refine ⟨var 0, var 0, zero, of_derivation .nil (permutes_identity one zero), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b _ _ _ heq
        rw [natMulTable_at, natMulTable_at] at heq
        ipra_derive [heq]
        have heq' : _ ⊢[PRAAx] pk (succ t) * succ a ≐ pk (succ t) * succ b :=
          (succ_pred_mul_prime t a).eqSymm.eqTrans
            ((congrSucc heq).eqTrans (succ_pred_mul_prime t b))
        exact succ_inj (mul_eq_cancel_at (prime_eq_succ_pred (pk_rank t).andE₂) heq')
      · intro l hl hhit
        exact ⟨hl, hhit⟩
      · intro l _ _
        rw [natMulTable_at, natSizeTable_at, natSizeTable_at]
        ipra_derive []
        exact (succ_pred_mul_prime t l).eqTrans
          (congrMul (succ_succ_natPrimeTable t (var 0)).eqSymm (.eqRefl _))
      · intro l _ hmiss
        have hge : le (one * X) (inst3 natMulTable t l (var 0)) ∈ theory M x := by
          rcases GeneratedModels.mem_or_iff.mp
            (of_derivation (M := M) (x := x) .nil (lt_or_le (inst3 natMulTable t l (var 0)) (one * X)))
            with hlt | hle
          · exact False.elim (hmiss hlt)
          · exact hle
        rw [natMulTable_at] at hge
        ipra_derive [hge]
        have hX_le : _ ⊢[PRAAx] le X (pk (succ t) * succ l) :=
          le_trans (le_congr (one_mul X) (.eqRefl _) hge)
            (le_congr (.eqRefl _) (succ_pred_mul_prime t l) (le_succ_self _))
        exact le_congr (.eqRefl X)
          (congrMul (succ_succ_natPrimeTable t (var 0)).eqSymm (.eqRefl _)) hX_le
      · intro l i hl hi hhit
        rw [natMultiple_iff hhit, natMultiple_iff hl]
        have hpk_lt : lt (pk (succ i)) (pk (succ t)) ∈ theory M x := by
          ipra_derive [hi]; exact pk_strict_mono hi
        constructor
        · intro hdv
          rw [natMulTable_at] at hdv
          ipra_derive [hdv, hpk_lt]
          exact Gcd.gauss
            (Gcd.gcd_distinct_primes (pk_rank i).andE₂ (pk_rank t).andE₂ (Common.ne_of_lt hpk_lt))
            (dvd_congr (succ_pred_mul_prime t l) hdv)
        · intro hdv
          rw [natMulTable_at]
          ipra_derive [hdv]
          have hdv' : _ ⊢[PRAAx] dvd (pk (succ i)) (pk (succ t) * succ l) :=
            dvd_congr (mul_comm _ _) (dvd_mul_all (pk (succ t)) hdv)
          exact dvd_congr (succ_pred_mul_prime t l).eqSymm hdv'
      · intro _ j _ _ _
        simp only [inst3, inst2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero]
        exact of_derivation .nil (.eqRefl zero)
    · intro _ _
      exact of_derivation .nil (.allI (.impI (.eqRefl _)))

/-- `natPrimeTable` on `[0, π(N₀ + 1))` hits every prime row in `natEulerTable` on `[0, N₀)`
exactly once. -/
theorem natPrimeRepeats {M : PRAModel} {x : M.V} (N₀ z : PTm 1) :
    repeats M x natPrimeTable natEulerTable natPrimeSelector natPrimeTable
      (pc (succ N₀)) N₀ (var 0) z one := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [natPrimeTable_at]
    ipra_derive [hi]
    have hle : _ ⊢[PRAAx] le (pk (succ i)) (succ N₀) :=
      le_trans (pk_le_pk hi) (pk_pc_le (succ N₀))
    have hss : _ ⊢[PRAAx] le (succ (succ (monus (pk (succ i)) two))) (succ N₀) :=
      le_congr (prime_eq_succ_succ (pk_rank i).andE₂) (.eqRefl _) hle
    exact le_of_succ_le_succ_np hss
  · intro i _
    refine (selected_natPrimeSelector_iff (inst2 natPrimeTable i (var 0)) z).mpr ?_
    ipra_derive []
    exact isP_of_prime (prime_congr (succ_succ_natPrimeTable i (var 0)).eqSymm (pk_rank i).andE₂)
  · intro i _
    simp only [natEulerTable, inst2, Syn.subst_var, Matrix.cons_val_zero]
    exact of_derivation .nil (.eqRefl _)
  · intro j hj hsel
    have hisP := (selected_natPrimeSelector_iff j z).mp hsel
    have hp : prime (succ (succ j)) ∈ theory M x := by
      ipra_derive [hisP]; exact prime_of_isP hisP
    let i₀ := pred (pc (succ (succ j)))
    have hi₀ : lt i₀ (pc (succ N₀)) ∈ theory M x := by
      ipra_derive [hp, hj]
      have hpc_pos : _ ⊢[PRAAx] le one (pc (succ (succ j))) := one_le_pc_of_prime hp
      have hpc_le : _ ⊢[PRAAx] le (pc (succ (succ j))) (pc (succ N₀)) :=
        pc_mono (Order.succ_le_succ hj)
      exact le_congr (succ_pred_of_pos hpc_pos).eqSymm (.eqRefl _) hpc_le
    have hhit : (inst2 natPrimeTable i₀ (var 0) ≐ j) ∈ theory M x := by
      ipra_derive [hp]
      have hpc_pos : _ ⊢[PRAAx] le one (pc (succ (succ j))) := one_le_pc_of_prime hp
      have hpk_eq : _ ⊢[PRAAx] pk (succ i₀) ≐ succ (succ j) :=
        (congrPk (succ_pred_of_pos hpc_pos)).eqTrans (pk_of_prime hp)
      have hss := (succ_succ_natPrimeTable i₀ (var 0)).eqTrans hpk_eq
      exact succ_inj (succ_inj hss)
    exact count_eq_one_of_inj_hit hi₀ hhit (fun i _ hgi => by
      ipra_derive [hgi, hhit]
      exact natPrimeTable_inj (var 0) (hgi.eqTrans hhit.eqSymm))

-- ============================================================================
-- Section 4: Unconditional Mertens upper bound on `ℕ` in pure embedded iPRA
-- ============================================================================

private theorem pw_two_le_sieveCutoff_single {Δ : List (Fm PTm 1)} {L : PTm 1} :
    Δ ⊢[PRAAx] le (pw two L) (sieveCutoff one one L one (num 3)) := by
  unfold sieveCutoff
  refine pw_le_pw_exp Common.one_le_two ?_
  have hm : Δ ⊢[PRAAx] le L (num 12 * one * L) := by
    ipra_le!
  have hv : Δ ⊢[PRAAx] le one (exponent (pw two (one * one))
      (GaussianCharacteristicSensitivity.sensitivity one (num 12 * one * L * num 3)) one (num 12 * one * L)) := by
    unfold exponent
    exact le_trans (by ipra_le! : Δ ⊢[PRAAx] le one (num 10)) (le_add_right _ _)
  exact le_trans hm (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hv))

/-- Model-point Mertens upper bound on `natEulerTable` / `natPrimeSelector`:
for `1 ≤ L` and `2 + N₀ ≤ 2^L`, `weight(N₀) ≤ 288 · L · denominator(N₀)`. -/
theorem natPrime_weight_upper_in_model {M : PRAModel} {x : M.V} {N₀ L : PTm 1} (z : PTm 1)
    (hL : le one L ∈ theory M x) (hN : le (two + N₀) (pw two L) ∈ theory M x) :
    le (weight natEulerTable natPrimeSelector N₀ z)
       (natMertensUpperConst * L * denominator natEulerTable N₀ z) ∈ theory M x := by
  let X := sieveCutoff one one L one (num 3)
  have hpow_le_X : le (pw two L) X ∈ theory M x := of_derivation .nil pw_two_le_sieveCutoff_single
  have hX_pos : le one X ∈ theory M x := by
    ipra_derive [hpow_le_X]
    exact le_trans (pw_one_le Common.one_le_two L) hpow_le_X
  have hcut : le (pc (succ N₀)) (pc X) ∈ theory M x := by
    ipra_derive [hN, hpow_le_X]
    exact pc_mono (le_trans
      (le_congr (.eqRefl (succ N₀)) (EulerDomination.two_add N₀).eqSymm (le_succ_self (succ N₀)))
      (le_trans hN hpow_le_X))
  have htable := natProductTable (M := M) (x := x) (N := pc (succ N₀)) (J := pc X) (X := X)
    hX_pos (of_derivation .nil (.eqRefl _))
  have hsingle := productTable.single_bound
    (d := one) (L := L) (C := one) (Z := num 3)
    hcut (of_derivation .nil (le_refl one)) (of_derivation .nil (le_refl one)) hL
    (of_derivation .nil (by ipra_le!)) htable
    (fun t ht => by
      ipra_derive [ht, hN]
      exact .andI (prime_congr (succ_succ_natPrimeTable t (var 0)).eqSymm (pk_rank t).andE₂)
        (le_congr (succ_succ_natPrimeTable t (var 0)).eqSymm (.eqRefl _)
          (le_trans (le_trans (pk_le_pk ht) (pk_pc_le (succ N₀)))
            (le_trans (le_congr (.eqRefl (succ N₀)) (EulerDomination.two_add N₀).eqSymm
              (le_succ_self (succ N₀))) hN))))
    (fun t ht => by
      ipra_derive [ht]
      have hle : _ ⊢[PRAAx] le (pk (succ t)) X :=
        le_trans (pk_le_pk ht) (pk_pc_le X)
      exact le_congr (succ_succ_natPrimeTable t (var 0)).eqSymm (.eqRefl _) hle)
    (fun b _ => natPrimeTable_count_le_one (pc X) (var 0) b)
    (natSizeTable_sorted (one * X))
    (fun l _ => by
      rw [natSizeTable_at]
      exact ⟨of_derivation .nil (Common.one_le_succ l),
        of_derivation .nil (lt_congr (.eqRefl l) (one_mul (succ l)).eqSymm (le_refl (succ l)))⟩)
  have hrep := (natPrimeRepeats (M := M) (x := x) N₀ z).upper hsingle
  ipra_derive [hrep]
  exact le_congr (pw_one _) (congrMul (.eqRefl _) (pw_one _)) hrep

private def mertensUpperQF : Fm PTm 1 :=
  le one (sndT (fstT (var 0))) ⟶
    le (two + fstT (fstT (var 0))) (pw two (sndT (fstT (var 0)))) ⟶
    le (ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector))
          (fstT (fstT (var 0))) (sndT (var 0)))
       (natMertensUpperConst * sndT (fstT (var 0)) *
          ap2 (prodF (WeightedSelection.base natEulerTable))
            (fstT (fstT (var 0))) (sndT (var 0)))

private theorem mertensUpper_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all mertensUpperQF := by
  refine pra_of_models (.all (.qf ⟨trivial, trivial, trivial⟩)) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  change mertensUpperQF ∈ theory M x
  unfold mertensUpperQF
  rw [mem_imp_iff, mem_imp_iff]
  intro hL hN
  exact natPrime_weight_upper_in_model (sndT (var 0)) hL hN

private theorem mertensUpper_open : ([] : List (Fm PTm 1)) ⊢[PRAAx] mertensUpperQF :=
  mertensUpper_closed.allOpen

/-- **Unconditional Mertens upper bound on `natEulerTable` in pure embedded iPRA**:
for `1 ≤ L` and `2 + N₀ ≤ 2^L`,
`weight(N₀) ≤ natMertensUpperConst · L · denominator(N₀)`. -/
theorem natPrime_weight_mertens_upper {N₀ L : PTm n} (z : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hN : Γ ⊢[PRAAx] le (two + N₀) (pw two L)) :
    Γ ⊢[PRAAx]
      le (ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N₀ z)
         (natMertensUpperConst * L *
            ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ z) := by
  have h0 : Γ ⊢[PRAAx] mertensUpperQF.subst ![pairT (pairT N₀ L) z] :=
    inst (Γ := Γ) mertensUpper_open ![pairT (pairT N₀ L) z]
  unfold mertensUpperQF at h0
  have hsubst_c : Syn.subst ![pairT (pairT N₀ L) z] (natMertensUpperConst : PTm 1) =
      (natMertensUpperConst : PTm n) := by
    simp [natMertensUpperConst, coefficient, pw, two]
  have hsubst_pw : ∀ u : PTm 1, Syn.subst ![pairT (pairT N₀ L) z] (pw (two : PTm 1) u) =
      pw (two : PTm n) (Syn.subst ![pairT (pairT N₀ L) z] u) := by
    intro u; simp [pw, two]
  simp only [Fm.subst_imp, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, hsubst_c, hsubst_pw,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h0
  have hfst1 : Γ ⊢[PRAAx] fstT (pairT (pairT N₀ L) z) ≐ pairT N₀ L := fst_pair _ _
  have hsnd : Γ ⊢[PRAAx] sndT (pairT (pairT N₀ L) z) ≐ z := snd_pair _ _
  have hN₀ : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT N₀ L) z)) ≐ N₀ :=
    (congrFst hfst1).eqTrans (fst_pair N₀ L)
  have hL_eq : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT N₀ L) z)) ≐ L :=
    (congrSnd hfst1).eqTrans (snd_pair N₀ L)
  have hL' : Γ ⊢[PRAAx] le one (sndT (fstT (pairT (pairT N₀ L) z))) :=
    le_congr (.eqRefl one) hL_eq.eqSymm hL
  have hN' : Γ ⊢[PRAAx] le (two + fstT (fstT (pairT (pairT N₀ L) z)))
      (pw two (sndT (fstT (pairT (pairT N₀ L) z)))) :=
    le_congr (congrAdd (.eqRefl two) hN₀.eqSymm)
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hL_eq.eqSymm) hN
  have hres := Prf.impE (Prf.impE h0 hL') hN'
  exact le_congr
    (congrAp2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) hN₀ hsnd)
    (congrMul (congrMul (.eqRefl _) hL_eq)
      (congrAp2 (prodF (WeightedSelection.base natEulerTable)) hN₀ hsnd))
    hres

/-- **Unconditional `PowerCleared` Mertens upper bound in pure embedded iPRA**:
for `1 ≤ L` and `2 ≤ M ≤ 2^L`, `A M ≤ natMertensUpperConst · L · Dn M`. -/
theorem A_le_mertens_mul_Dn {M L : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hM2 : Γ ⊢[PRAAx] le two M) (hML : Γ ⊢[PRAAx] le M (pw two L)) :
    Γ ⊢[PRAAx] le (PowerCleared.A M) (natMertensUpperConst * L * PowerCleared.Dn M) := by
  let N₀ := monus M two
  have h2N : Γ ⊢[PRAAx] two + N₀ ≐ M := (eq_add_of_le hM2).eqSymm
  have hup := natPrime_weight_mertens_upper (zero : PTm n) hL
    (le_congr h2N.eqSymm (.eqRefl _) hML)
  have hden_pos : Γ ⊢[PRAAx] le one (ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ zero) := by
    refine prod_one_le_bounded _ zero N₀ (.allImpI ?_)
    simp only [WeightedSelection.base, natEulerTable, inst2, PTm.subst_succ, Syn.subst_var,
      Matrix.cons_val_zero]
    exact Common.one_le_succ _
  have hid : Γ ⊢[PRAAx]
      ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N₀ zero *
        PowerCleared.Dn M ≐
      ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ zero * PowerCleared.A M :=
    (congrMul (.eqRefl _) (congrAp2 (prodF PowerCleared.dB) h2N.eqSymm (.eqRefl zero))).eqTrans
      ((natPrime_weight_mul_Dn_eq N₀ zero).eqTrans
        (congrMul (.eqRefl _) (congrAp2 (prodF PowerCleared.pB) h2N (.eqRefl zero))))
  exact Common.mul_cancel_le hden_pos
    (le_congr hid
      (by ipra_ring : Γ ⊢[PRAAx]
        natMertensUpperConst * L * ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ zero *
          PowerCleared.Dn M ≐
        ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ zero *
          (natMertensUpperConst * L * PowerCleared.Dn M))
      (mul_le_mul_right (PowerCleared.Dn M) hup))

/-- **Unconditional dyadic Euler-product upper bound in pure embedded iPRA**:
for all `t : PTm n`, `ProdP (2^t) ≤ natMertensUpperConst · (t + 1) · DenE (2^t)`. -/
theorem dyadic_euler_product_upper (t : PTm n) :
    Γ ⊢[PRAAx] le (PowerCleared.ProdP (pw two t))
      (natMertensUpperConst * succ t * PowerCleared.DenE (pw two t)) := by
  have hp_pos : Γ ⊢[PRAAx] le one (pw two t) := pw_one_le Common.one_le_two t
  have hM2 : Γ ⊢[PRAAx] le two (succ (pw two t)) := Common.succ_le_succ hp_pos
  have hML : Γ ⊢[PRAAx] le (succ (pw two t)) (pw two (succ t)) := by
    have hpow : Γ ⊢[PRAAx] pw two (succ t) ≐ pw two t + pw two t :=
      (pw_succ two t).eqTrans (by ipra_ring)
    exact le_congr (succ_eq_add_one (pw two t)).eqSymm hpow.eqSymm
      (add_le_add_left (pw two t) hp_pos)
  exact A_le_mertens_mul_Dn (Common.one_le_succ t) hM2 hML

/-- Unconditional model-point `up_H` bound at `m = one` along `dyadicEulerSchedule`. -/
theorem natPrime_dyadicSchedule_up_H_m1 {D : PRAModel} {x : D.V} {E₀ k : PTm 1} (z : PTm 1)
    (hE₀ : le two E₀ ∈ theory D x) :
    le (pw (weight natEulerTable natPrimeSelector (inst2 dyadicEulerSchedule k E₀) z) one)
       (natMertensUpperConst * (E₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) one)
       ∈ theory D x := by
  ipra_derive [hE₀]
  have hL : _ ⊢[PRAAx] le one (E₀ + k) := le_trans (le_succ_self one) (le_trans hE₀ (le_add_right E₀ k))
  have hup := natPrime_weight_mertens_upper z hL
    (le_congr (.eqRefl _) (two_add_dyadicEulerSchedule hE₀) (le_refl _))
  exact le_congr (pw_one _).eqSymm (congrMul (.eqRefl _) (pw_one _).eqSymm) hup

/-- Unconditional model-point `up_H` bound at `m = one` along `geomEulerSchedule`. -/
theorem natPrime_geomSchedule_up_H_m1 {D : PRAModel} {x : D.V} {E₀ R k : PTm 1} (z : PTm 1)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x) :
    le (pw (weight natEulerTable natPrimeSelector (inst2 geomEulerSchedule k (pairT E₀ R)) z) one)
       (natMertensUpperConst * (E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) one)
       ∈ theory D x := by
  ipra_derive [hE₀, hR]
  have hL : _ ⊢[PRAAx] le one (E₀ * pw R k) :=
    Common.one_le_mul _ _ (le_trans (le_succ_self one) hE₀)
      (pw_one_le (le_trans (le_succ_self one) hR) k)
  have hup := natPrime_weight_mertens_upper z hL
    (le_congr (.eqRefl _) (two_add_geomEulerSchedule hE₀ hR) (le_refl _))
  exact le_congr (pw_one _).eqSymm (congrMul (.eqRefl _) (pw_one _).eqSymm) hup

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
