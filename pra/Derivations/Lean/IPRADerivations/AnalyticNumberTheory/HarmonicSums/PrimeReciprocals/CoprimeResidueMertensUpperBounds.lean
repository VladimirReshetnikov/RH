import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelCountEstimate
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.NatPrimeEulerDominationBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitRank
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimeRank
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.GeneratedModels.HistogramProductIdentity

/-! # Periodic coprime-residue sieve engine and unconditional `p ≡ 1 (mod q)` Mertens upper bound

Generalizes `NatPrimeMertensUpperBounds` (`M₀ = 1, r = 1`) to an arbitrary modulus
`M₀ ≥ 1` and an arbitrary balanced `M₀`-periodic multiplicative group action of rank
`r ≥ 1` on positive integers coprime to `M₀`:

1. **Section 1**: Strictly increasing tables `copSizeTable M₀` (positive integers coprime
   to `M₀`), `copPrimeTable M₀` (primes coprime to `M₀`, shifted by `2`), and
   `copMulTable M₀ X` (multiplication table with overflow sentinel `one * X`).
2. **Section 2**: `periodicCoprimeAction` structure and its sieve engine proving
   `productTable`, `labelCountBound` (with `H = M₀, e = one`), and the resulting
   Mertens upper bound on `natEulerTable` via `productTable.weight_bound_of_counts`
   and `NaturalHistogram.mapped_ratio_eq` (with modular inverses built from `Euler.euler_at`).
3. **Section 3**: Instantiation on reduced residues modulo `q ≥ 1` (`M₀ = q, r = phi q`)
   and lifting via `ModelCompleteness.pra_of_models` to pure embedded iPRA (`Γ ⊢[PRAAx]`):
   - `modOnePrime_weight_mertens_upper` (unconditional `up_H` for `p ≡ 1 (mod q)` at `m = phi q`)
   - `modOnePrime_dyadicSchedule_up_H` and `modOnePrime_geomSchedule_up_H`.

No direct `GRH/` or `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted indicator)
open FactorVector (subst_isP)
open GeneratedModels (theory of_derivation mem_imp_iff mem_neg_iff mem_and_iff mem_or_iff)
open GeneratedModels.TermHull (bounded_iff)
open HarmonicUpper.Division (productStep multiple)
open ModelCompleteness (PRAModel pra_of_models)
open NaturalHistogram (count_sum indicator_at delta_at mapped_ratio_eq)
open PrimeRank (pc pk pc_mono pk_spec pk_rank pk_pc_le pk_of_prime)
open Primes (prime lpf lpf_prime lpf_dvd)
open RationalFiniteSum (dyadicCost)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open Totient (phi)
open Valuation (isP isP_01 prime_congr isP_of_prime prime_of_isP)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Local arithmetic, order, and substitution helpers
-- ============================================================================

private theorem le_of_eq_cr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl a) h (le_refl a)

private theorem le_of_succ_le_succ_cr {a b : PTm n} (h : Γ ⊢[PRAAx] le (succ a) (succ b)) :
    Γ ⊢[PRAAx] le a b :=
  (succ_monus_succ a b).eqSymm.eqTrans h

private theorem succ_pred_of_pos_cr {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] succ (pred a) ≐ a :=
  (Common.pos_of_one_le h).eqSymm

private theorem pk_le_pk_cr {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (pk a) (pk b) :=
  PrimeRank.pk_le_of (le_trans h (pk_spec b).andE₂)

private theorem congrPk_cr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] pk a ≐ pk b :=
  le_antisymm (pk_le_pk_cr (le_of_eq_cr h)) (pk_le_pk_cr (le_of_eq_cr h.eqSymm))

private theorem pk_strict_mono_cr {t₁ t₂ : PTm n} (h : Γ ⊢[PRAAx] lt t₁ t₂) :
    Γ ⊢[PRAAx] lt (pk (succ t₁)) (pk (succ t₂)) := by
  refine .orE (lt_or_le (pk (succ t₁)) (pk (succ t₂))) Prf.hyp0 ?_
  have hpc : (le (pk (succ t₂)) (pk (succ t₁)) :: Γ) ⊢[PRAAx] le (succ t₂) (succ t₁) :=
    le_congr (pk_rank t₂).andE₁ (pk_rank t₁).andE₁ (pc_mono Prf.hyp0)
  exact le_lt_absurd _ hpc (Order.succ_le_succ h.wk)

private theorem succ_succ_le_pk_succ (k : PTm n) :
    Γ ⊢[PRAAx] le (succ (succ k)) (pk (succ k)) := by
  ipra_induct k using [subst_le, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact (pk_rank zero).andE₂.andE₁
  · ipra_step [ih] using [subst_le, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact lt_of_le_of_lt ih (pk_strict_mono_cr (le_refl _))

private theorem le_quo_of_prime_mul_cr {q k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hdiv : Γ ⊢[PRAAx] dvd q k) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (quo k q) ⋏ lt (quo k q) k := by
  let m := quo k q
  have hfac : Γ ⊢[PRAAx] k ≐ q * m := factor_of_dvd hdiv
  have hm_pos : Γ ⊢[PRAAx] le one m := by
    refine .orE (zero_or_succ m) ?_ (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _))
    have h0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] k ≐ zero :=
      hfac.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))
    exact le_lt_absurd _ (le_congr (.eqRefl one) h0 hk.wk) (le_refl one)
  have h2m : Γ ⊢[PRAAx] le (two * m) k :=
    le_congr (.eqRefl _) hfac.eqSymm (mul_le_mul_right m hq)
  have hadd : Γ ⊢[PRAAx] le (succ m) (two * m) :=
    le_congr (succ_eq_add_one m).eqSymm
      (by ipra_ring : Γ ⊢[PRAAx] m + m ≐ two * m)
      (add_le_add_left m hm_pos)
  exact .andI hm_pos (le_trans hadd h2m)

private theorem coprime_of_gt_prime {q M₀ : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hM₀ : Γ ⊢[PRAAx] le one M₀) (hlt : Γ ⊢[PRAAx] lt M₀ q) :
    Γ ⊢[PRAAx] gcd q M₀ ≐ one := by
  refine gcd_prime hq (.impI ?_)
  have hle : ((rem M₀ q ≐ zero) :: Γ) ⊢[PRAAx] le q M₀ :=
    dvd_le_of_pos Prf.hyp0 (Common.pos_of_one_le hM₀.wk)
  exact le_lt_absurd _ hle hlt.wk

private theorem mul_pow_pred_phi_rem {a M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hcop : Γ ⊢[PRAAx] gcd a M₀ ≐ one) :
    Γ ⊢[PRAAx] rem (a * pw a (pred (phi M₀))) M₀ ≐ rem one M₀ := by
  have hphi : Γ ⊢[PRAAx] le one (phi M₀) := AnalyticNumberTheory.Order.phi_positive hM₀
  have hpow : Γ ⊢[PRAAx] a * pw a (pred (phi M₀)) ≐ pw a (phi M₀) :=
    (mul_comm a (pw a (pred (phi M₀)))).eqTrans
      ((pw_succ a (pred (phi M₀))).eqSymm.eqTrans
        (congrAp2 powF (succ_pred_of_pos_cr hphi) (.eqRefl a)))
  exact (congrAp2 remF hpow (.eqRefl M₀)).eqTrans (Euler.euler_at hcop (Common.pos_of_one_le hM₀))

private theorem pow_pred_phi_mul_rem {a M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hcop : Γ ⊢[PRAAx] gcd a M₀ ≐ one) :
    Γ ⊢[PRAAx] rem (pw a (pred (phi M₀)) * a) M₀ ≐ rem one M₀ :=
  (congrAp2 remF (mul_comm _ _) (.eqRefl M₀)).eqTrans (mul_pow_pred_phi_rem hM₀ hcop)

private theorem subst_pk_cr {m : ℕ} (σ : Fin n → PTm m) (k : PTm n) :
    Syn.subst σ (pk k) = pk (Syn.subst σ k) := by
  simp only [pk, BoundedReflection.wit, BoundedReflection.nB,
    PTm.subst_succ, PrimeRank.E, PrimeRank.geB, PrimeRank.stepE,
    subst_ap2, ConciseIPRA.PTm.subst_zero]

private theorem subst_var_id_1 (t : PTm 1) : Syn.subst (![var 0] : Fin 1 → PTm 1) t = t := by
  have h : (![var 0] : Fin 1 → PTm 1) = var := by
    funext i; fin_cases i; rfl
  rw [h, Syn.subst_id]

private theorem subst_lift2 (t : PTm 1) (a : PTm 1) :
    Syn.subst ![a, var 0] (Syn.subst (![var 1] : Fin 1 → PTm 2) t) = t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, var 0] ((![var 1] : Fin 1 → PTm 2) i)) = ![var 0] := by
    funext i; fin_cases i; rfl
  exact (congrArg (fun σ => Syn.subst σ t) h).trans (subst_var_id_1 t)

private theorem subst_lift2_var1 (t : PTm 1) (a : PTm 2) :
    Syn.subst ![a, var 1] (Syn.subst (![var 1] : Fin 1 → PTm 2) t) = Syn.shift t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, var 1] ((![var 1] : Fin 1 → PTm 2) i)) =
      fun i : Fin 1 => var i.succ := by
    funext i; fin_cases i; rfl
  exact congrArg (fun σ => Syn.subst σ t) h

private theorem subst_lift3 (t : PTm 1) (a b : PTm 1) :
    Syn.subst ![a, b, var 0] (Syn.subst (![var 2] : Fin 1 → PTm 3) t) = t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, b, var 0] ((![var 2] : Fin 1 → PTm 3) i)) = ![var 0] := by
    funext i; fin_cases i; rfl
  exact (congrArg (fun σ => Syn.subst σ t) h).trans (subst_var_id_1 t)

private theorem subst_lift3_var1 (t : PTm 1) (a b : PTm 2) :
    Syn.subst ![a, b, var 1] (Syn.subst (![var 2] : Fin 1 → PTm 3) t) = Syn.shift t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, b, var 1] ((![var 2] : Fin 1 → PTm 3) i)) =
      fun i : Fin 1 => var i.succ := by
    funext i; fin_cases i; rfl
  exact congrArg (fun σ => Syn.subst σ t) h

private theorem subst_rank_cr {m : ℕ} (σ : Fin n → PTm m) (K : PTm 2) (x p : PTm n) :
    Syn.subst σ (FilteredEnumeration.rank K x p) =
      FilteredEnumeration.rank K (Syn.subst σ x) (Syn.subst σ p) := by
  simp only [FilteredEnumeration.rank, subst_ap2]

private theorem subst_sel_cr {m : ℕ} (σ : Fin n → PTm m) (K : PTm 2) (r P p : PTm n) :
    Syn.subst σ (FilteredEnumeration.sel K r P p) =
      FilteredEnumeration.sel K (Syn.subst σ r) (Syn.subst σ P) (Syn.subst σ p) := by
  simp only [FilteredEnumeration.sel, BoundedReflection.wit, BoundedReflection.nB,
    subst_ap2, subst_pairT]

private theorem subst_phi_cr {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (phi q) = phi (Syn.subst σ q) := by
  simp only [phi, subst_ap2]

private theorem rank_zero_cr (K : PTm 2) (p : PTm n) :
    Γ ⊢[PRAAx] FilteredEnumeration.rank K zero p ≐ zero :=
  FilteredEnumeration.rank_zero K p

private theorem rank_mono_cr (K : PTm 2) {x x' : PTm n} (h : Γ ⊢[PRAAx] le x x') (p : PTm n) :
    Γ ⊢[PRAAx] le (FilteredEnumeration.rank K x p) (FilteredEnumeration.rank K x' p) :=
  FilteredEnumeration.rank_mono K h p

private theorem rank_congr_cr (K : PTm 2) {x x' p p' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hp : Γ ⊢[PRAAx] p ≐ p') :
    Γ ⊢[PRAAx] FilteredEnumeration.rank K x p ≐ FilteredEnumeration.rank K x' p' :=
  congrAp2 (sumF (BoundedReflection.sgB K)) hx hp

private theorem rem_mod_one (x : PTm n) : Γ ⊢[PRAAx] rem x one ≐ zero :=
  Order.eq_zero_of_lt_one (div_mod_at (x := x) (.eqRefl one)).andE₂

private theorem rem_self_cr (q : PTm n) : Γ ⊢[PRAAx] rem q q ≐ zero :=
  (congrAp2 remF (zero_add q).eqSymm (.eqRefl q)).eqTrans
    ((rem_add_of_dvd zero (dvd_refl q)).eqTrans (rem_zero q))

private theorem mertens_cancel_comm {C L D₁ D₂ : PTm n} :
    Γ ⊢[PRAAx] C * L * D₁ * D₂ ≐ D₁ * (C * L * D₂) := by ipra_ring

private theorem count_eq_one_of_inj_hit_cr {M : PRAModel} {x : M.V} {g : PTm 2}
    {J y u i₀ : PTm 1}
    (hi₀ : lt i₀ J ∈ theory M x)
    (hhit : (inst2 g i₀ y ≐ u) ∈ theory M x)
    (hinj : ∀ i, lt i J ∈ theory M x → (inst2 g i y ≐ u) ∈ theory M x → (i ≐ i₀) ∈ theory M x) :
    (NaturalHistogram.count g J y u ≐ one) ∈ theory M x := by
  have hall : Fm.all (lt (var 0) (Syn.shift J) ⟶
      (inst2 (rowB (NaturalHistogram.hits g)) (var 0) (Syn.shift (pairT u y)) ≐
       inst2 (dB (succ (zero : PTm 2))) (var 0) (Syn.shift (pairT i₀ zero)))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ J).mpr ?_
    · exact trivial
    intro i hi
    simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    by_cases heq : (i ≐ i₀) ∈ theory M x
    · have hgu : (inst2 g i y ≐ u) ∈ theory M x := by
        ipra_derive [heq, hhit]
        exact (congrInst2 g heq (.eqRefl y)).eqTrans hhit
      ipra_derive [heq, hgu]
      refine (indicator_at g u i y).eqTrans ?_
      refine (eqb_of_eq hgu).eqTrans ?_
      refine ((delta_at (succ (zero : PTm 2)) i₀ i zero).eqTrans ?_).eqSymm
      have h1 : [i ≐ i₀, inst2 g i y ≐ u] ⊢[PRAAx]
          inst2 (succ (zero : PTm 2)) i zero ≐ one := by
        simp only [inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        exact .eqRefl one
      exact (congrMul (eqb_of_eq heq.eqSymm) h1).eqTrans (one_mul one)
    · have hne1 : neg (inst2 g i y ≐ u) ∈ theory M x :=
        mem_neg_iff.mpr (fun h => heq (hinj i hi h))
      have hne2 : neg (i₀ ≐ i) ∈ theory M x :=
        mem_neg_iff.mpr (fun h => heq (by ipra_derive [h]; exact h.eqSymm))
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

private theorem count_eq_zero_of_miss_cr {M : PRAModel} {x : M.V} {g : PTm 2}
    {J y u : PTm 1}
    (hmiss : ∀ i, lt i J ∈ theory M x → (inst2 g i y ≐ u) ∉ theory M x) :
    (NaturalHistogram.count g J y u ≐ zero) ∈ theory M x := by
  have hall : Fm.all (lt (var 0) (Syn.shift J) ⟶
      (inst2 (rowB (NaturalHistogram.hits g)) (var 0) (Syn.shift (pairT u y)) ≐ zero)) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ J).mpr ?_
    · exact trivial
    intro i hi
    simp only [Fm.subst_eq, subst_inst2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
    have hne : neg (inst2 g i y ≐ u) ∈ theory M x := mem_neg_iff.mpr (hmiss i hi)
    ipra_derive [hne]
    exact (indicator_at g u i y).eqTrans (eqb_of_ne hne)
  ipra_derive [hall]
  exact (count_sum g J y u).eqTrans (sum_zero_of_bounded _ _ _ hall)

private theorem gcd_add_modulus {a M₀ : PTm n} :
    Γ ⊢[PRAAx] gcd (a + M₀) M₀ ≐ gcd a M₀ :=
  (Gcd.gcd_rem (a + M₀) M₀).eqSymm.eqTrans
    ((Gcd.congrGcd (rem_add_of_dvd a (dvd_refl M₀)) (.eqRefl M₀)).eqTrans (Gcd.gcd_rem a M₀))

private def shiftedBody (F : PTm 2) : PTm 2 := inst2 F (fstT (var 1) + var 0) (sndT (var 1))

private theorem shiftedBody_at (F : PTm 2) (a k z : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedBody F) k (pairT a z) ≐ inst2 F (a + k) z := by
  have h0 : Syn.subst ![k, pairT a z] (shiftedBody F) =
      inst2 F (fstT (pairT a z) + k) (sndT (pairT a z)) := by
    simp only [shiftedBody, subst_inst2, PTm.subst_add, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT a z] (shiftedBody F) ≐ inst2 F (a + k) z
  rw [h0]
  exact congrInst2 F (congrAdd (fst_pair a z) (.eqRefl k)) (snd_pair a z)

private theorem sum_add_cr (F : PTm 2) (a b z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF F) (a + b) z ≐
      ap2 (sumF F) a z + ap2 (sumF (shiftedBody F)) b (pairT a z) := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF F) (Syn.shift a + var 0) (Syn.shift z) ≐
      ap2 (sumF F) (Syn.shift a) (Syn.shift z) +
        ap2 (sumF (shiftedBody F)) (var 0) (pairT (Syn.shift a) (Syn.shift z))
  have hres : Γ ⊢[PRAAx] P.subst (Syn.inst b) := by
    refine qfIndUpTo b trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, subst_pairT, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      exact (congrAp2 (sumF F) (add_zero a) (.eqRefl z)).eqTrans
        (((add_zero _).eqSymm).eqTrans (congrAdd (.eqRefl _) (sum_zero _ (pairT a z)).eqSymm))
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, subst_pairT, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      ipra_enter [_hk]
      let Δ := lt (var 0) (Syn.shift b) :: P :: Γ.map Fm.shift
      have hlhs : Δ ⊢[PRAAx] _ :=
        (congrAp2 (sumF F) (add_succ (Syn.shift a) (var 0)) (.eqRefl (Syn.shift z))).eqTrans
          (sum_succ' F (Syn.shift a + var 0) (Syn.shift z))
      have hterm := shiftedBody_at (Γ := Δ) F (Syn.shift a) (var 0) (Syn.shift z)
      have hrhs := (congrAdd (.eqRefl (ap2 (sumF F) (Syn.shift a) (Syn.shift z)))
        ((sum_succ' (shiftedBody F) (var 0) (pairT (Syn.shift a) (Syn.shift z))).eqTrans
          (congrAdd (.eqRefl _) hterm))).eqTrans (add_assoc _ _ _).eqSymm
      exact hlhs.eqTrans ((congrAdd Prf.hyp1 (.eqRefl _)).eqTrans hrhs.eqSymm)
  simpa only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using hres

private theorem sum_le_len_of_le_one (F : PTm 2) (K z : PTm n)
    (hle : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶ le (inst2 F (var 0) (Syn.shift z)) one)) :
    Γ ⊢[PRAAx] le (ap2 (sumF F) K z) K := by
  let P : Fm PTm (n + 1) := le (ap2 (sumF F) (var 0) (Syn.shift z)) (var 0)
  have hcap : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (sum_zero F z).eqSymm (.eqRefl zero) (le_refl zero)
    · simp only [P, subst_le, subst_ap2, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      ipra_enter [hk]
      let Δ := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
      have hterm : Δ ⊢[PRAAx] le (inst2 F (var 0) (Syn.shift z)) one := by
        have h' : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) ⟶
            le (inst2 F (var 0) (Syn.shift z)) one := by
          simpa [Δ] using ((hle.allOpen.wk (ψ := P)).wk (ψ := lt (var 0) (Syn.shift K)))
        exact h'.impE hk
      have hih : Δ ⊢[PRAAx] le (ap2 (sumF F) (var 0) (Syn.shift z)) (var 0) := Prf.hyp1
      exact le_congr (sum_succ' F (var 0) (Syn.shift z)).eqSymm (succ_eq_add_one _).eqSymm
        (Common.add_le_add hih hterm)
  simpa only [P, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hcap

private theorem up_shift_zero : Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))) 0 = var 0 := rfl

private theorem up_shift_succ (i : Fin n) :
    Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i.succ = var i.succ.succ := rfl

private theorem shift_all_per2 {F : PTm 2} {M₀ z : PTm n}
    (hper : Γ ⊢[PRAAx] Fm.all (inst2 F (var 0 + Syn.shift M₀) (Syn.shift z) ≐
      inst2 F (var 0) (Syn.shift z))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (inst2 F (var 0 + Syn.shift (Syn.shift M₀))
      (Syn.shift (Syn.shift z)) ≐ inst2 F (var 0) (Syn.shift (Syn.shift z))) := by
  have h := hper.shift
  simpa only [Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_eq, subst_inst2, PTm.subst_add,
    Syn.subst_subst, Syn.subst_var, up_shift_zero, up_shift_succ] using h

private theorem inst2_per_at {F : PTm 2} {M₀ z : PTm n}
    (hper : Γ ⊢[PRAAx] Fm.all (inst2 F (var 0 + Syn.shift M₀) (Syn.shift z) ≐
      inst2 F (var 0) (Syn.shift z))) (t : PTm n) :
    Γ ⊢[PRAAx] inst2 F (t + M₀) z ≐ inst2 F t z := by
  simpa only [Fm.subst_eq, subst_inst2, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using hper.allE t

private theorem shift_all_per3 {act : PTm 3} {M₀ j y : PTm n}
    (hper : Γ ⊢[PRAAx] Fm.all (inst3 act (var 0 + Syn.shift M₀) (Syn.shift j) (Syn.shift y) ≐
      inst3 act (var 0) (Syn.shift j) (Syn.shift y))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all
      (inst3 act (var 0 + Syn.shift (Syn.shift M₀)) (Syn.shift (Syn.shift j)) (Syn.shift (Syn.shift y)) ≐
        inst3 act (var 0) (Syn.shift (Syn.shift j)) (Syn.shift (Syn.shift y))) := by
  have h := hper.shift
  simpa only [Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_eq, subst_inst3, PTm.subst_add,
    Syn.subst_subst, Syn.subst_var, up_shift_zero, up_shift_succ] using h

private theorem inst3_per_at {act : PTm 3} {M₀ j y : PTm n}
    (hper : Γ ⊢[PRAAx] Fm.all (inst3 act (var 0 + Syn.shift M₀) (Syn.shift j) (Syn.shift y) ≐
      inst3 act (var 0) (Syn.shift j) (Syn.shift y))) (t : PTm n) :
    Γ ⊢[PRAAx] inst3 act (t + M₀) j y ≐ inst3 act t j y := by
  simpa only [Fm.subst_eq, subst_inst3, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using hper.allE t

private theorem shift_all_le1 {F : PTm 2} {z : PTm n}
    (hle : Γ ⊢[PRAAx] Fm.all (le (inst2 F (var 0) (Syn.shift z)) one)) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (le (inst2 F (var 0) (Syn.shift (Syn.shift z))) one) := by
  have h := hle.shift
  simpa only [Fm.shift, Syn.shift, Fm.subst_all, subst_le, subst_inst2, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_subst, Syn.subst_var,
    up_shift_zero, up_shift_succ] using h

private theorem le1_inst2_at {F : PTm 2} {z : PTm n}
    (hle : Γ ⊢[PRAAx] Fm.all (le (inst2 F (var 0) (Syn.shift z)) one)) (t : PTm n) :
    Γ ⊢[PRAAx] le (inst2 F t z) one := by
  simpa only [subst_le, subst_inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hle.allE t

private theorem periodic_add_mul_inst2 (F : PTm 2) (a M₀ z k : PTm n)
    (hper : Γ ⊢[PRAAx] Fm.all (inst2 F (var 0 + Syn.shift M₀) (Syn.shift z) ≐
      inst2 F (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] inst2 F (a + M₀ * k) z ≐ inst2 F a z := by
  let P : Fm PTm (n + 1) :=
    inst2 F (Syn.shift a + Syn.shift M₀ * var 0) (Syn.shift z) ≐
      inst2 F (Syn.shift a) (Syn.shift z)
  have hres : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_inst2, PTm.subst_add, PTm.subst_mul,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact congrInst2 F ((congrAdd (.eqRefl a) (mul_zero M₀)).eqTrans (add_zero a)) (.eqRefl z)
    · simp only [P, Fm.subst_eq, subst_inst2, PTm.subst_add, PTm.subst_mul,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      ipra_enter [_hj]
      let Δ := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have hp' : Δ ⊢[PRAAx] _ :=
        inst2_per_at (((shift_all_per2 hper).wk (ψ := P)).wk (ψ := lt (var 0) (Syn.shift k)))
          (Syn.shift a + Syn.shift M₀ * var 0)
      have hre : Δ ⊢[PRAAx] Syn.shift a + Syn.shift M₀ * succ (var 0) ≐
          (Syn.shift a + Syn.shift M₀ * var 0) + Syn.shift M₀ := by ipra_ring
      exact (congrInst2 F hre (.eqRefl (Syn.shift z))).eqTrans (hp'.eqTrans Prf.hyp1)
  simpa only [P, Fm.subst_eq, subst_inst2, PTm.subst_add, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hres

private theorem periodic_add_mul_inst3 (act : PTm 3) (a M₀ j y k : PTm n)
    (hper : Γ ⊢[PRAAx] Fm.all (inst3 act (var 0 + Syn.shift M₀) (Syn.shift j) (Syn.shift y) ≐
      inst3 act (var 0) (Syn.shift j) (Syn.shift y))) :
    Γ ⊢[PRAAx] inst3 act (a + M₀ * k) j y ≐ inst3 act a j y := by
  let P : Fm PTm (n + 1) :=
    inst3 act (Syn.shift a + Syn.shift M₀ * var 0) (Syn.shift j) (Syn.shift y) ≐
      inst3 act (Syn.shift a) (Syn.shift j) (Syn.shift y)
  have hres : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_inst3, PTm.subst_add, PTm.subst_mul,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact congrInst3 act ((congrAdd (.eqRefl a) (mul_zero M₀)).eqTrans (add_zero a))
        (.eqRefl j) (.eqRefl y)
    · simp only [P, Fm.subst_eq, subst_inst3, PTm.subst_add, PTm.subst_mul,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      ipra_enter [_ht]
      let Δ := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have hp' : Δ ⊢[PRAAx] _ :=
        inst3_per_at (((shift_all_per3 hper).wk (ψ := P)).wk (ψ := lt (var 0) (Syn.shift k)))
          (Syn.shift a + Syn.shift M₀ * var 0)
      have hre : Δ ⊢[PRAAx] Syn.shift a + Syn.shift M₀ * succ (var 0) ≐
          (Syn.shift a + Syn.shift M₀ * var 0) + Syn.shift M₀ := by ipra_ring
      exact (congrInst3 act hre (.eqRefl (Syn.shift j)) (.eqRefl (Syn.shift y))).eqTrans
        (hp'.eqTrans Prf.hyp1)
  simpa only [P, Fm.subst_eq, subst_inst3, PTm.subst_add, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hres

-- ============================================================================
-- Section 1: Coprime size, prime, and multiplication tables for modulus `M₀ ≥ 1`
-- ============================================================================

/-- Retention predicate for `m` such that `gcd (m + 1) M₀ = 1`. -/
def copSizePred : PTm 2 := eqb (gcd (succ (var 0)) (var 1)) one

private theorem inst2_copSizePred (m M₀ : PTm n) :
    inst2 copSizePred m M₀ = eqb (gcd (succ m) M₀) one := by
  simp only [inst2, copSizePred, subst_eqb, Gcd.subst_gcd, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem copSizePred_kept {m M₀ : PTm n} (h : Γ ⊢[PRAAx] gcd (succ m) M₀ ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 copSizePred m M₀ ≐ zero) := by
  rw [inst2_copSizePred]
  exact .impI (BoundedReflection.one_ne_zero _ ((eqb_of_eq h.wk).eqSymm.eqTrans Prf.hyp0))

private theorem gcd_of_copSizePred_kept {m M₀ : PTm n}
    (h : Γ ⊢[PRAAx] neg (inst2 copSizePred m M₀ ≐ zero)) :
    Γ ⊢[PRAAx] gcd (succ m) M₀ ≐ one := by
  rw [inst2_copSizePred] at h
  exact Common.eq_of_eqb_ne h

/-- Number of positive integers `≤ X` coprime to `M₀`. -/
def copSizeCount (X M₀ : PTm n) : PTm n := FilteredEnumeration.rank copSizePred X M₀

/-- The `l`-th positive integer coprime to `M₀` (0-indexed: `copSizeVal 0 M₀ = 1`). -/
def copSizeVal (l M₀ : PTm n) : PTm n :=
  succ (FilteredEnumeration.sel copSizePred l (M₀ * succ l) M₀)

/-- Size table parameterized by `M₀ : PTm 1`. -/
def copSizeTable (M₀ : PTm 1) : PTm 2 := copSizeVal (var 0) (Syn.subst ![var 1] M₀)

theorem copSizeTable_at (M₀ l : PTm 1) :
    inst2 (copSizeTable M₀) l (var 0) = copSizeVal l M₀ := by
  simp only [inst2, copSizeTable, copSizeVal, PTm.subst_succ, PTm.subst_mul,
    subst_sel_cr, Syn.subst_var, Matrix.cons_val_zero, subst_lift2]

private theorem copSize_horizon (l M₀ : PTm n) (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] lt l (FilteredEnumeration.rank copSizePred (M₀ * succ l) M₀) := by
  ipra_induct l using [subst_lt, subst_rank_cr, PTm.subst_mul, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · have h0lt : Γ ⊢[PRAAx] lt zero (M₀ * succ zero) :=
      le_congr (.eqRefl one) (Common.mul_one_right M₀).eqSymm hM₀
    have hkept : Γ ⊢[PRAAx] neg (inst2 copSizePred zero M₀ ≐ zero) :=
      copSizePred_kept (Gcd.coprime_of_one_add_mul (M := M₀) (u := zero)
        ((congrAdd (.eqRefl one) (mul_zero M₀)).eqTrans (add_zero one)).eqSymm)
    exact le_congr (congrSucc (rank_zero_cr copSizePred M₀)) (.eqRefl _)
      (FilteredEnumeration.rank_lt_of_kept copSizePred hkept h0lt)
  · ipra_step [ih] using [subst_lt, subst_rank_cr, PTm.subst_mul, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [M₀]
    have hM₀' : Δ ⊢[PRAAx] le one M₀' := (Order.shift_one_le hM₀).wk
    have hm_lt : Δ ⊢[PRAAx] lt (M₀' * succ k) (M₀' * succ (succ k)) :=
      le_congr (succ_eq_add_one (M₀' * succ k)).eqSymm (mul_succ M₀' (succ k)).eqSymm
        (add_le_add_left (M₀' * succ k) hM₀')
    have hkept : Δ ⊢[PRAAx] neg (inst2 copSizePred (M₀' * succ k) M₀' ≐ zero) :=
      copSizePred_kept (Gcd.coprime_of_one_add_mul (M := M₀') (u := succ k)
        ((succ_eq_add_one _).eqTrans (add_comm _ _)))
    have hstep := FilteredEnumeration.rank_lt_of_kept copSizePred hkept hm_lt
    exact le_trans (Common.succ_le_succ ih) hstep

theorem copSizeVal_coprime {l M₀ : PTm n} (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] gcd (copSizeVal l M₀) M₀ ≐ one :=
  gcd_of_copSizePred_kept
    (FilteredEnumeration.sel_spec copSizePred (copSize_horizon l M₀ hM₀)).andE₂.andE₁

theorem copSizeVal_pos {l M₀ : PTm n} : Γ ⊢[PRAAx] le one (copSizeVal l M₀) :=
  Common.one_le_succ _

theorem copSizeVal_rank {l M₀ : PTm n} (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] FilteredEnumeration.rank copSizePred (pred (copSizeVal l M₀)) M₀ ≐ l := by
  have hs := (FilteredEnumeration.sel_spec copSizePred (copSize_horizon l M₀ hM₀)).andE₂.andE₂
  exact (rank_congr_cr copSizePred (pred_succ _) (.eqRefl M₀)).eqTrans hs

private theorem copSizeVal_congr {l₁ l₂ M₀ : PTm n} (h : Γ ⊢[PRAAx] l₁ ≐ l₂) :
    Γ ⊢[PRAAx] copSizeVal l₁ M₀ ≐ copSizeVal l₂ M₀ := by
  unfold copSizeVal
  exact congrSucc (FilteredEnumerationCode.sel_congr copSizePred h (congrMul (.eqRefl M₀) (congrSucc h)) (.eqRefl M₀))

theorem copSizeVal_zero {M₀ : PTm n} (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] copSizeVal zero M₀ ≐ one := by
  have h0lt : Γ ⊢[PRAAx] lt zero (M₀ * succ zero) :=
    le_congr (.eqRefl one) (Common.mul_one_right M₀).eqSymm hM₀
  have hkept : Γ ⊢[PRAAx] neg (inst2 copSizePred zero M₀ ≐ zero) :=
    copSizePred_kept (Gcd.coprime_of_one_add_mul (M := M₀) (u := zero)
      ((congrAdd (.eqRefl one) (mul_zero M₀)).eqTrans (add_zero one)).eqSymm)
  have hsel := FilteredEnumeration.sel_rank copSizePred h0lt hkept
  exact congrSucc ((FilteredEnumerationCode.sel_congr copSizePred
    (rank_zero_cr copSizePred M₀).eqSymm (.eqRefl _) (.eqRefl M₀)).eqTrans hsel)

theorem copSizeVal_of_coprime {u M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hu : Γ ⊢[PRAAx] le one u) (hcop : Γ ⊢[PRAAx] gcd u M₀ ≐ one) :
    Γ ⊢[PRAAx] copSizeVal (FilteredEnumeration.rank copSizePred (pred u) M₀) M₀ ≐ u := by
  let r := FilteredEnumeration.rank copSizePred (pred u) M₀
  have hsp : Γ ⊢[PRAAx] succ (pred u) ≐ u := succ_pred_of_pos_cr hu
  have hkept : Γ ⊢[PRAAx] neg (inst2 copSizePred (pred u) M₀ ≐ zero) :=
    copSizePred_kept ((Gcd.congrGcd hsp (.eqRefl M₀)).eqTrans hcop)
  have hlt : Γ ⊢[PRAAx] lt (pred u) (M₀ * succ r) := by
    refine .orE (lt_or_le (pred u) (M₀ * succ r)) Prf.hyp0 ?_
    exact le_lt_absurd _ (rank_mono_cr copSizePred Prf.hyp0 M₀) (copSize_horizon r M₀ hM₀.wk)
  exact (congrSucc (FilteredEnumeration.sel_rank copSizePred hlt hkept)).eqTrans hsp

theorem copSizeVal_strict {l₁ l₂ M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (h : Γ ⊢[PRAAx] lt l₁ l₂) :
    Γ ⊢[PRAAx] lt (copSizeVal l₁ M₀) (copSizeVal l₂ M₀) := by
  refine .orE (lt_or_le (copSizeVal l₁ M₀) (copSizeVal l₂ M₀)) Prf.hyp0 ?_
  have hpred : (le (copSizeVal l₂ M₀) (copSizeVal l₁ M₀) :: Γ) ⊢[PRAAx]
      le (pred (copSizeVal l₂ M₀)) (pred (copSizeVal l₁ M₀)) :=
    le_of_succ_le_succ_cr (le_congr (succ_pred_of_pos_cr copSizeVal_pos).eqSymm
      (succ_pred_of_pos_cr copSizeVal_pos).eqSymm Prf.hyp0)
  have hrank : (le (copSizeVal l₂ M₀) (copSizeVal l₁ M₀) :: Γ) ⊢[PRAAx] le l₂ l₁ :=
    le_congr (copSizeVal_rank hM₀.wk) (copSizeVal_rank hM₀.wk) (rank_mono_cr copSizePred hpred M₀)
  exact le_lt_absurd _ hrank h.wk

private theorem copSizeVal_inj {l₁ l₂ M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (heq : Γ ⊢[PRAAx] copSizeVal l₁ M₀ ≐ copSizeVal l₂ M₀) :
    Γ ⊢[PRAAx] l₁ ≐ l₂ :=
  (copSizeVal_rank hM₀).eqSymm.eqTrans
    ((rank_congr_cr copSizePred (congrPred heq) (.eqRefl M₀)).eqTrans (copSizeVal_rank hM₀))

theorem le_copSizeVal {l M₀ : PTm n} (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] le (succ l) (copSizeVal l M₀) := by
  have hcnt : Γ ⊢[PRAAx] le (FilteredEnumeration.rank copSizePred (pred (copSizeVal l M₀)) M₀)
      (pred (copSizeVal l M₀)) :=
    FilteredEnumerationCode.count_le copSizePred (pred (copSizeVal l M₀)) M₀
  exact le_congr (.eqRefl (succ l)) (succ_pred_of_pos_cr copSizeVal_pos)
    (Common.succ_le_succ (le_congr (copSizeVal_rank hM₀) (.eqRefl _) hcnt))



theorem lt_copSizeCount_of_le {l X M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hle : Γ ⊢[PRAAx] le (copSizeVal l M₀) X) :
    Γ ⊢[PRAAx] lt l (copSizeCount X M₀) := by
  have hs := FilteredEnumeration.sel_spec copSizePred (copSize_horizon l M₀ hM₀)
  exact le_congr (congrSucc hs.andE₂.andE₂) (.eqRefl _)
    (FilteredEnumeration.rank_lt_of_kept copSizePred hs.andE₂.andE₁ hle)

theorem le_of_lt_copSizeCount {l X M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hlt : Γ ⊢[PRAAx] lt l (copSizeCount X M₀)) :
    Γ ⊢[PRAAx] le (copSizeVal l M₀) X := by
  refine .orE (lt_or_le X (copSizeVal l M₀)) ?_ Prf.hyp0
  have hX_le : (lt X (copSizeVal l M₀) :: Γ) ⊢[PRAAx] le X (pred (copSizeVal l M₀)) :=
    le_of_succ_le_succ_cr (le_congr (.eqRefl _) (succ_pred_of_pos_cr copSizeVal_pos).eqSymm Prf.hyp0)
  have hrank : (lt X (copSizeVal l M₀) :: Γ) ⊢[PRAAx] le (copSizeCount X M₀) l :=
    le_congr (.eqRefl _) (copSizeVal_rank hM₀.wk) (rank_mono_cr copSizePred hX_le M₀)
  exact le_lt_absurd _ hrank hlt.wk

theorem copSizeCount_le_self (X M₀ : PTm n) : Γ ⊢[PRAAx] le (copSizeCount X M₀) X :=
  FilteredEnumerationCode.count_le copSizePred X M₀

theorem copSizeTable_sorted {M : PRAModel} {x : M.V} (M₀ E : PTm 1)
    (hM₀ : le one M₀ ∈ theory M x) : sorted M x (copSizeTable M₀) E := by
  intro i _
  rw [copSizeTable_at, copSizeTable_at]
  ipra_derive [hM₀]
  refine .orE (zero_or_succ i) ?_ ?_
  · have hpi : ((i ≐ zero) :: [le one M₀]) ⊢[PRAAx] pred i ≐ i :=
      ((congrPred Prf.hyp0).eqTrans pred_zero).eqTrans Prf.hyp0.eqSymm
    exact le_of_eq_cr (copSizeVal_congr hpi)
  · have hlt : ((i ≐ succ (pred i)) :: [le one M₀]) ⊢[PRAAx] lt (pred i) i :=
      le_congr (.eqRefl (succ (pred i))) Prf.hyp0.eqSymm (le_refl (succ (pred i)))
    exact le_trans (le_succ_self _) (copSizeVal_strict hM₀.wk hlt)

/-- Retention predicate for `m` such that `m + 2` is prime and coprime to `M₀`. -/
def copPrimePred : PTm 2 :=
  isP (succ (succ (var 0))) * eqb (gcd (succ (succ (var 0))) (var 1)) one

private theorem inst2_copPrimePred (m M₀ : PTm n) :
    inst2 copPrimePred m M₀ = isP (succ (succ m)) * eqb (gcd (succ (succ m)) M₀) one := by
  unfold copPrimePred inst2
  rw [PTm.subst_mul, subst_isP]
  simp only [subst_eqb, Gcd.subst_gcd, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem copPrimePred_kept {m M₀ : PTm n}
    (hp : Γ ⊢[PRAAx] prime (succ (succ m))) (hcop : Γ ⊢[PRAAx] gcd (succ (succ m)) M₀ ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 copPrimePred m M₀ ≐ zero) := by
  rw [inst2_copPrimePred]
  have h1 : Γ ⊢[PRAAx] isP (succ (succ m)) * eqb (gcd (succ (succ m)) M₀) one ≐ one :=
    (congrMul (isP_of_prime hp) (eqb_of_eq hcop)).eqTrans (one_mul one)
  exact .impI (BoundedReflection.one_ne_zero _ (h1.wk.eqSymm.eqTrans Prf.hyp0))

private theorem of_copPrimePred_kept {m M₀ : PTm n}
    (h : Γ ⊢[PRAAx] neg (inst2 copPrimePred m M₀ ≐ zero)) :
    Γ ⊢[PRAAx] prime (succ (succ m)) ⋏ (gcd (succ (succ m)) M₀ ≐ one) := by
  rw [inst2_copPrimePred] at h
  have hne1 : Γ ⊢[PRAAx] neg (isP (succ (succ m)) ≐ zero) :=
    .impI (.impE h.wk (mul_eq_zero_of_left Prf.hyp0))
  have hne2 : Γ ⊢[PRAAx] neg (eqb (gcd (succ (succ m)) M₀) one ≐ zero) :=
    .impI (.impE h.wk (mul_eq_zero_of_right Prf.hyp0))
  have hp : Γ ⊢[PRAAx] prime (succ (succ m)) :=
    .orE (isP_01 (succ (succ m))) (.botE _ (hne1.wk.impE Prf.hyp0)) (prime_of_isP Prf.hyp0)
  exact .andI hp (Common.eq_of_eqb_ne hne2)

/-- Number of primes `p` with `p - 2 < P` and `gcd(p, M₀) = 1`. -/
def copPrimeCount (P M₀ : PTm n) : PTm n := FilteredEnumeration.rank copPrimePred P M₀

/-- The `t`-th prime coprime to `M₀`, shifted down by `2`. -/
def copPrimeVal (t M₀ : PTm n) : PTm n :=
  FilteredEnumeration.sel copPrimePred t (pred (pk (succ (M₀ + t)))) M₀

/-- Prime table parameterized by `M₀ : PTm 1` (shifted down by `2`). -/
def copPrimeTable (M₀ : PTm 1) : PTm 2 := copPrimeVal (var 0) (Syn.subst ![var 1] M₀)

theorem copPrimeTable_at (M₀ t : PTm 1) :
    inst2 (copPrimeTable M₀) t (var 0) = copPrimeVal t M₀ := by
  simp only [inst2, copPrimeTable, copPrimeVal, PTm.subst_pred, PTm.subst_add, PTm.subst_succ,
    subst_sel_cr, subst_pk_cr, Syn.subst_var, Matrix.cons_val_zero, subst_lift2]

private theorem copPrimeVal_congr {t₁ t₂ M₀ : PTm n} (h : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] copPrimeVal t₁ M₀ ≐ copPrimeVal t₂ M₀ := by
  unfold copPrimeVal
  exact FilteredEnumerationCode.sel_congr copPrimePred h
    (congrPred (congrPk_cr (congrSucc (congrAdd (.eqRefl M₀) h)))) (.eqRefl M₀)

private theorem copPrime_horizon (t M₀ : PTm n) (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] lt t (FilteredEnumeration.rank copPrimePred (pred (pk (succ (M₀ + t)))) M₀) := by
  ipra_induct t using [subst_lt, subst_rank_cr, PTm.subst_pred, PTm.subst_add, PTm.subst_succ,
    subst_pk_cr, ConciseIPRA.PTm.subst_zero]
  · let q := pk (succ (M₀ + zero))
    let m := monus q two
    have hq_p : Γ ⊢[PRAAx] prime q := (pk_rank (M₀ + zero)).andE₂
    have hm_eq : Γ ⊢[PRAAx] succ (succ m) ≐ q := (prime_eq_succ_succ hq_p).eqSymm
    have hM_lt_q : Γ ⊢[PRAAx] lt M₀ q :=
      le_trans (Common.succ_le_succ (le_congr (.eqRefl M₀) (add_zero M₀).eqSymm (le_refl M₀)))
        (le_trans (le_succ_self (succ (M₀ + zero))) (succ_succ_le_pk_succ (M₀ + zero)))
    have hkept : Γ ⊢[PRAAx] neg (inst2 copPrimePred m M₀ ≐ zero) :=
      copPrimePred_kept (prime_congr hm_eq.eqSymm hq_p)
        ((Gcd.congrGcd hm_eq (.eqRefl M₀)).eqTrans (coprime_of_gt_prime hq_p hM₀ hM_lt_q))
    have hlt : Γ ⊢[PRAAx] lt m (pred q) :=
      le_of_succ_le_succ_cr
        (le_congr (.eqRefl _) (hm_eq.eqTrans (prime_eq_succ_pred hq_p)) (le_refl _))
    exact le_trans (Common.one_le_succ _)
      (FilteredEnumeration.rank_lt_of_kept copPrimePred hkept hlt)
  · ipra_step [ih] using [subst_lt, subst_rank_cr, PTm.subst_pred, PTm.subst_add, PTm.subst_succ,
      subst_pk_cr, ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [M₀]
    let q₁ := pk (succ (M₀' + k))
    let q₂ := pk (succ (M₀' + succ k))
    let m₂ := monus q₂ two
    have hq₁_p : Δ ⊢[PRAAx] prime q₁ := (pk_rank (M₀' + k)).andE₂
    have hq₂_p : Δ ⊢[PRAAx] prime q₂ := (pk_rank (M₀' + succ k)).andE₂
    have hm₂_eq : Δ ⊢[PRAAx] succ (succ m₂) ≐ q₂ := (prime_eq_succ_succ hq₂_p).eqSymm
    have hM_lt_q₂ : Δ ⊢[PRAAx] lt M₀' q₂ :=
      le_trans (Common.succ_le_succ (le_add_right M₀' (succ k)))
        (le_trans (le_succ_self (succ (M₀' + succ k))) (succ_succ_le_pk_succ (M₀' + succ k)))
    have hM₀' : Δ ⊢[PRAAx] le one M₀' := (Order.shift_one_le hM₀).wk
    have hkept : Δ ⊢[PRAAx] neg (inst2 copPrimePred m₂ M₀' ≐ zero) :=
      copPrimePred_kept (prime_congr hm₂_eq.eqSymm hq₂_p)
        ((Gcd.congrGcd hm₂_eq (.eqRefl M₀')).eqTrans (coprime_of_gt_prime hq₂_p hM₀' hM_lt_q₂))
    have hq₁_lt_q₂ : Δ ⊢[PRAAx] lt q₁ q₂ :=
      pk_strict_mono_cr (le_congr (.eqRefl _) (add_succ M₀' k).eqSymm (le_refl (succ (M₀' + k))))
    have hpred_le_m₂ : Δ ⊢[PRAAx] le (pred q₁) m₂ :=
      le_of_succ_le_succ_cr
        (le_congr (prime_eq_succ_pred hq₁_p)
          (succ_inj (hm₂_eq.eqTrans (prime_eq_succ_pred hq₂_p))).eqSymm
          (le_of_succ_le_succ_cr (le_congr (.eqRefl _) (prime_eq_succ_pred hq₂_p) hq₁_lt_q₂)))
    have hm₂_lt_pred : Δ ⊢[PRAAx] lt m₂ (pred q₂) :=
      le_of_succ_le_succ_cr
        (le_congr (.eqRefl _) (hm₂_eq.eqTrans (prime_eq_succ_pred hq₂_p)) (le_refl _))
    have hstep := FilteredEnumeration.rank_lt_of_kept copPrimePred hkept hm₂_lt_pred
    have hmono := rank_mono_cr copPrimePred hpred_le_m₂ M₀'
    exact le_trans (Common.succ_le_succ ih) (le_trans (Common.succ_le_succ hmono) hstep)

theorem copPrimeVal_spec {t M₀ : PTm n} (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] prime (succ (succ (copPrimeVal t M₀))) ⋏
      (gcd (succ (succ (copPrimeVal t M₀))) M₀ ≐ one) :=
  of_copPrimePred_kept
    (FilteredEnumeration.sel_spec copPrimePred (copPrime_horizon t M₀ hM₀)).andE₂.andE₁

theorem copPrimeVal_rank {t M₀ : PTm n} (hM₀ : Γ ⊢[PRAAx] le one M₀) :
    Γ ⊢[PRAAx] FilteredEnumeration.rank copPrimePred (copPrimeVal t M₀) M₀ ≐ t :=
  (FilteredEnumeration.sel_spec copPrimePred (copPrime_horizon t M₀ hM₀)).andE₂.andE₂

theorem copPrimeVal_of_coprime_prime {q M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hq : Γ ⊢[PRAAx] prime q) (hcop : Γ ⊢[PRAAx] gcd q M₀ ≐ one) :
    Γ ⊢[PRAAx] copPrimeVal (FilteredEnumeration.rank copPrimePred (monus q two) M₀) M₀ ≐
      monus q two := by
  let m := monus q two
  let r := FilteredEnumeration.rank copPrimePred m M₀
  have hm_eq : Γ ⊢[PRAAx] succ (succ m) ≐ q := (prime_eq_succ_succ hq).eqSymm
  have hkept : Γ ⊢[PRAAx] neg (inst2 copPrimePred m M₀ ≐ zero) :=
    copPrimePred_kept (prime_congr hm_eq.eqSymm hq) ((Gcd.congrGcd hm_eq (.eqRefl M₀)).eqTrans hcop)
  have hlt : Γ ⊢[PRAAx] lt m (pred (pk (succ (M₀ + r)))) := by
    refine .orE (lt_or_le m (pred (pk (succ (M₀ + r))))) Prf.hyp0 ?_
    exact le_lt_absurd _ (rank_mono_cr copPrimePred Prf.hyp0 M₀) (copPrime_horizon r M₀ hM₀.wk)
  exact FilteredEnumeration.sel_rank copPrimePred hlt hkept

theorem copPrimeVal_of_coprime_prime_shift {j M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hp : Γ ⊢[PRAAx] prime (succ (succ j)))
    (hcop : Γ ⊢[PRAAx] gcd (succ (succ j)) M₀ ≐ one) :
    Γ ⊢[PRAAx] copPrimeVal (FilteredEnumeration.rank copPrimePred j M₀) M₀ ≐ j := by
  have hm : Γ ⊢[PRAAx] monus (succ (succ j)) two ≐ j := by
    exact (succ_monus_succ (succ j) one).eqTrans ((succ_monus_succ j zero).eqTrans (monus_zero j))
  exact (copPrimeVal_congr (rank_congr_cr copPrimePred hm.eqSymm (.eqRefl M₀))).eqTrans
    ((copPrimeVal_of_coprime_prime hM₀ hp hcop).eqTrans hm)

theorem copPrimeVal_strict {t₁ t₂ M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (h : Γ ⊢[PRAAx] lt t₁ t₂) :
    Γ ⊢[PRAAx] lt (copPrimeVal t₁ M₀) (copPrimeVal t₂ M₀) := by
  refine .orE (lt_or_le (copPrimeVal t₁ M₀) (copPrimeVal t₂ M₀)) Prf.hyp0 ?_
  have hrank : (le (copPrimeVal t₂ M₀) (copPrimeVal t₁ M₀) :: Γ) ⊢[PRAAx] le t₂ t₁ :=
    le_congr (copPrimeVal_rank hM₀.wk) (copPrimeVal_rank hM₀.wk)
      (rank_mono_cr copPrimePred Prf.hyp0 M₀)
  exact le_lt_absurd _ hrank h.wk

private theorem copPrimeVal_inj {t₁ t₂ M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (heq : Γ ⊢[PRAAx] copPrimeVal t₁ M₀ ≐ copPrimeVal t₂ M₀) :
    Γ ⊢[PRAAx] t₁ ≐ t₂ :=
  (copPrimeVal_rank hM₀).eqSymm.eqTrans
    ((rank_congr_cr copPrimePred heq (.eqRefl M₀)).eqTrans (copPrimeVal_rank hM₀))

theorem lt_copPrimeCount_of_lt {t P M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hlt : Γ ⊢[PRAAx] lt (copPrimeVal t M₀) P) :
    Γ ⊢[PRAAx] lt t (copPrimeCount P M₀) := by
  have hs := FilteredEnumeration.sel_spec copPrimePred (copPrime_horizon t M₀ hM₀)
  exact le_congr (congrSucc hs.andE₂.andE₂) (.eqRefl _)
    (FilteredEnumeration.rank_lt_of_kept copPrimePred hs.andE₂.andE₁ hlt)

theorem lt_of_lt_copPrimeCount {t P M₀ : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀) (hlt : Γ ⊢[PRAAx] lt t (copPrimeCount P M₀)) :
    Γ ⊢[PRAAx] lt (copPrimeVal t M₀) P := by
  refine .orE (lt_or_le (copPrimeVal t M₀) P) Prf.hyp0 ?_
  have hrank : (le P (copPrimeVal t M₀) :: Γ) ⊢[PRAAx] le (copPrimeCount P M₀) t :=
    le_congr (.eqRefl _) (copPrimeVal_rank hM₀.wk) (rank_mono_cr copPrimePred Prf.hyp0 M₀)
  exact le_lt_absurd _ hrank hlt.wk

theorem copPrimeCount_le_self (P M₀ : PTm n) : Γ ⊢[PRAAx] le (copPrimeCount P M₀) P :=
  FilteredEnumerationCode.count_le copPrimePred P M₀

private theorem copPrimeTable_count_le_one {M : PRAModel} {x : M.V} (M₀ J u : PTm 1)
    (hM₀ : le one M₀ ∈ theory M x) :
    le (NaturalHistogram.count (copPrimeTable M₀) J (var 0) u) one ∈ theory M x := by
  by_cases hex : ∃ i₀, lt i₀ J ∈ theory M x ∧ (inst2 (copPrimeTable M₀) i₀ (var 0) ≐ u) ∈ theory M x
  · obtain ⟨i₀, hi₀, hhit⟩ := hex
    have h1 := count_eq_one_of_inj_hit_cr hi₀ hhit (fun i _ hgi => by
      rw [copPrimeTable_at] at hgi hhit
      ipra_derive [hM₀, hgi, hhit]
      exact copPrimeVal_inj hM₀ (hgi.eqTrans hhit.eqSymm))
    ipra_derive [h1]
    exact le_of_eq_cr h1
  · have h0 := count_eq_zero_of_miss_cr (g := copPrimeTable M₀) (J := J) (y := var 0) (u := u)
      (fun i hi hgi => hex ⟨i, hi, hgi⟩)
    ipra_derive [h0]
    exact le_congr h0.eqSymm (.eqRefl one) (zero_le one)

/-- Multiplication table on coprime entries, with overflow sentinel `one * X`. -/
def copMulVal (t l M₀ X : PTm n) : PTm n :=
  let prod := succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀
  eqb (monus prod X) zero * FilteredEnumeration.rank copSizePred (pred prod) M₀ +
    monus one (eqb (monus prod X) zero) * (one * X)

/-- Parameterized multiplication table for modulus `M₀` and cutoff `X`. -/
def copMulTable (M₀ X : PTm 1) : PTm 3 :=
  copMulVal (var 0) (var 1) (Syn.subst ![var 2] M₀) (Syn.subst ![var 2] X)

theorem copMulTable_at (M₀ X t l : PTm 1) :
    inst3 (copMulTable M₀ X) t l (var 0) = copMulVal t l M₀ X := by
  simp only [inst3, copMulTable, copMulVal, copPrimeVal, copSizeVal,
    PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_succ, PTm.subst_pred,
    subst_eqb, subst_rank_cr, subst_sel_cr, subst_pk_cr,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    subst_lift3]

private theorem copMulVal_of_le {t l M₀ X : PTm n}
    (hle : Γ ⊢[PRAAx] le (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X) :
    Γ ⊢[PRAAx] copMulVal t l M₀ X ≐
      FilteredEnumeration.rank copSizePred
        (pred (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀)) M₀ := by
  unfold copMulVal
  have hb : Γ ⊢[PRAAx] eqb (monus (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X) zero ≐ one :=
    eqb_of_eq hle
  have hm : Γ ⊢[PRAAx]
      monus one (eqb (monus (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X) zero) ≐ zero :=
    (congrMonus (.eqRefl one) hb).eqTrans (monus_self one)
  exact (congrAdd ((congrMul hb (.eqRefl _)).eqTrans (one_mul _))
    ((congrMul hm (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _)

private theorem copMulVal_of_gt {t l M₀ X : PTm n}
    (hgt : Γ ⊢[PRAAx] lt X (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀)) :
    Γ ⊢[PRAAx] copMulVal t l M₀ X ≐ one * X := by
  unfold copMulVal
  have hne : Γ ⊢[PRAAx] neg (monus (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X ≐ zero) :=
    .impI (le_lt_absurd _ Prf.hyp0 hgt.wk)
  have hb : Γ ⊢[PRAAx] eqb (monus (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X) zero ≐ zero :=
    eqb_of_ne hne
  have hm : Γ ⊢[PRAAx]
      monus one (eqb (monus (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X) zero) ≐ one :=
    (congrMonus (.eqRefl one) hb).eqTrans (monus_zero one)
  exact (congrAdd ((congrMul hb (.eqRefl _)).eqTrans (zero_mul _))
    ((congrMul hm (.eqRefl _)).eqTrans (one_mul _))).eqTrans (zero_add _)

private theorem copMulVal_in_range_iff {M : PRAModel} {x : M.V} {t l M₀ X : PTm 1}
    (hM₀ : le one M₀ ∈ theory M x) :
    lt (copMulVal t l M₀ X) (one * X) ∈ theory M x ↔
      le (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X ∈ theory M x := by
  constructor
  · intro hlt
    rcases mem_or_iff.mp
      (of_derivation (M := M) (x := x) .nil
        (lt_or_le X (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀))) with hgt | hle
    · exfalso
      exact (show Fm.bot ∈ theory M x from by
        ipra_derive [hgt, hlt]
        exact le_lt_absurd _ (le_of_eq_cr (one_mul X).eqSymm)
          (lt_congr (copMulVal_of_gt hgt) (one_mul X) hlt))
    · exact hle
  · intro hle
    ipra_derive [hM₀, hle]
    let prod := succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀
    have hprod_pos : [le one M₀, le prod X] ⊢[PRAAx] le one prod :=
      Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)
    have hpred_lt : _ ⊢[PRAAx] lt (pred prod) X :=
      le_congr (succ_pred_of_pos_cr hprod_pos).eqSymm (.eqRefl X) hle
    have hrank_le : [le one M₀, le prod X] ⊢[PRAAx]
        le (FilteredEnumeration.rank copSizePred (pred prod) M₀) (pred prod) :=
      copSizeCount_le_self (pred prod) M₀
    have hrank_lt_X : _ ⊢[PRAAx]
        lt (FilteredEnumeration.rank copSizePred (pred prod) M₀) (one * X) :=
      lt_congr (.eqRefl _) (one_mul X).eqSymm (lt_of_le_of_lt hrank_le hpred_lt)
    exact lt_congr (copMulVal_of_le hle).eqSymm (.eqRefl _) hrank_lt_X

private theorem copMulVal_readback {t l M₀ X : PTm n}
    (hM₀ : Γ ⊢[PRAAx] le one M₀)
    (hle : Γ ⊢[PRAAx] le (succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀) X) :
    Γ ⊢[PRAAx] copSizeVal (copMulVal t l M₀ X) M₀ ≐
      succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀ := by
  let prod := succ (succ (copPrimeVal t M₀)) * copSizeVal l M₀
  have hprod_pos : Γ ⊢[PRAAx] le one prod :=
    Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)
  have hprod_cop : Γ ⊢[PRAAx] gcd prod M₀ ≐ one :=
    DiophantineNumberTheory.Coprime.coprime_mul_left
      (copPrimeVal_spec hM₀).andE₂ (copSizeVal_coprime hM₀)
  exact (copSizeVal_congr (copMulVal_of_le hle)).eqTrans
    (copSizeVal_of_coprime hM₀ hprod_pos hprod_cop)

-- ============================================================================
-- Section 2: General `periodicCoprimeAction` sieve engine
-- ============================================================================

/-- Action table indexed by rows of `copSizeTable M₀`. -/
def copActionTable (act : PTm 3) (M₀ : PTm 1) : PTm 3 :=
  inst3 act (inst2 (copSizeTable M₀) (var 0) (var 2)) (var 1) (var 2)

private theorem copActionTable_at (act : PTm 3) (M₀ l j : PTm 1) :
    inst3 (copActionTable act M₀) l j (var 0) = inst3 act (copSizeVal l M₀) j (var 0) := by
  change Syn.subst ![l, j, var 0] (copActionTable act M₀) = _
  rw [copActionTable, subst_inst3]
  have h0 : Syn.subst ![l, j, var 0] (inst2 (copSizeTable M₀) (var 0) (var 2)) =
      copSizeVal l M₀ := by
    rw [subst_inst2]
    have hs : Syn.subst ![l, j, var 0] (var 0 : PTm 3) = l := by simp
    have hs2 : Syn.subst ![l, j, var 0] (var 2 : PTm 3) = var 0 := by simp
    rw [hs, hs2]
    exact copSizeTable_at M₀ l
  have h1 : Syn.subst ![l, j, var 0] (var 1 : PTm 3) = j := by simp
  have h2 : Syn.subst ![l, j, var 0] (var 2 : PTm 3) = var 0 := by simp
  rw [h0, h1, h2]

/-- Indicator for positive integer `m + 1` coprime to `M₀` sending label `j` to `i`. -/
def copPeriodFiber (act : PTm 3) (M₀ i j : PTm 1) : PTm 2 :=
  eqb (gcd (succ (var 0)) (Syn.subst ![var 1] M₀)) one *
    eqb (inst3 act (succ (var 0)) (Syn.subst ![var 1] j) (var 1)) (Syn.subst ![var 1] i)

private theorem copPeriodFiber_at (act : PTm 3) (M₀ i j m : PTm 1) :
    inst2 (copPeriodFiber act M₀ i j) m (var 0) =
      eqb (gcd (succ m) M₀) one * eqb (inst3 act (succ m) j (var 0)) i := by
  simp only [inst2, copPeriodFiber, PTm.subst_mul, subst_eqb, Gcd.subst_gcd, subst_inst3,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_zero, subst_lift2]

/-- A balanced `M₀`-periodic multiplicative action of rank `r` on units mod `M₀`,
compatible with a prime-table selector `W`. -/
structure periodicCoprimeAction (M : PRAModel) (x : M.V) (act : PTm 3) (W : PTm 2)
    (M₀ r : PTm 1) : Prop where
  mod_pos : le one M₀ ∈ theory M x
  rank_pos : le one r ∈ theory M x
  range : ∀ a j, (gcd a M₀ ≐ one) ∈ theory M x → lt j r ∈ theory M x →
    lt (inst3 act a j (var 0)) r ∈ theory M x
  one_fixes : ∀ j, lt j r ∈ theory M x →
    (inst3 act one j (var 0) ≐ j) ∈ theory M x
  periodic : ∀ j, lt j r ∈ theory M x →
    Fm.all (inst3 act (var 0 + Syn.shift M₀) (Syn.shift j) (var 1) ≐
      inst3 act (var 0) (Syn.shift j) (var 1)) ∈ theory M x
  hom : ∀ a b j, (gcd a M₀ ≐ one) ∈ theory M x → (gcd b M₀ ≐ one) ∈ theory M x →
    lt j r ∈ theory M x →
    (inst3 act (a * b) j (var 0) ≐ inst3 act a (inst3 act b j (var 0)) (var 0)) ∈ theory M x
  selected_fixes : ∀ t j, lt j r ∈ theory M x →
    selected M x W t (var 0) →
    (inst3 act (succ (succ (copPrimeVal t M₀))) j (var 0) ≐ j) ∈ theory M x
  balanced : ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    (ap2 (sumF (copPeriodFiber act M₀ i j)) M₀ (var 0) ≐
      ap2 (sumF (copPeriodFiber act M₀ i zero)) M₀ (var 0)) ∈ theory M x

private theorem act_congr_rem {M : PRAModel} {x : M.V} {act : PTm 3} {W : PTm 2}
    {M₀ r : PTm 1} (h : periodicCoprimeAction M x act W M₀ r)
    {a b j : PTm 1} (hj : lt j r ∈ theory M x)
    (hrem : (rem a M₀ ≐ rem b M₀) ∈ theory M x) :
    (inst3 act a j (var 0) ≐ inst3 act b j (var 0)) ∈ theory M x := by
  have step : ∀ c, (inst3 act c j (var 0) ≐ inst3 act (rem c M₀) j (var 0)) ∈ theory M x := by
    intro c
    ipra_derive [hm := h.mod_pos, hper := h.periodic j hj]
    have hdiv : _ ⊢[PRAAx] c ≐ rem c M₀ + M₀ * quo c M₀ :=
      (div_mod_at (x := c) (Common.pos_of_one_le hm)).andE₁.eqTrans (add_comm _ _)
    exact (congrInst3 act hdiv (.eqRefl j) (.eqRefl (var 0))).eqTrans
      (periodic_add_mul_inst3 act (rem c M₀) M₀ j (var 0) (quo c M₀) hper)
  have ha := step a
  have hb := step b
  ipra_derive [ha, hb, hrem]
  exact ha.eqTrans ((congrInst3 act hrem (.eqRefl j) (.eqRefl (var 0))).eqTrans hb.eqSymm)

private theorem copAction_perm_at {Δ : List (Fm PTm 1)} (act : PTm 3) (j p b : PTm 1) :
    let p_perm : PTm 2 := inst3 act (fstT (fstT (var 1))) (var 0) (sndT (var 1))
    let z : PTm 1 := pairT (pairT p b) (var 0)
    Δ ⊢[PRAAx] inst2 p_perm j z ≐ inst3 act p j (var 0) := by
  intro p_perm z
  have h1 : Δ ⊢[PRAAx] fstT (fstT z) ≐ p := (congrFst (fst_pair _ _)).eqTrans (fst_pair p b)
  have h2 : Δ ⊢[PRAAx] sndT z ≐ var 0 := snd_pair _ _
  simp only [p_perm, inst2, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 act h1 (.eqRefl j) h2

private theorem copAction_back_at {Δ : List (Fm PTm 1)} (act : PTm 3) (j p b : PTm 1) :
    let back_perm : PTm 2 := inst3 act (sndT (fstT (var 1))) (var 0) (sndT (var 1))
    let z : PTm 1 := pairT (pairT p b) (var 0)
    Δ ⊢[PRAAx] inst2 back_perm j z ≐ inst3 act b j (var 0) := by
  intro back_perm z
  have h1 : Δ ⊢[PRAAx] sndT (fstT z) ≐ b := (congrSnd (fst_pair _ _)).eqTrans (snd_pair p b)
  have h2 : Δ ⊢[PRAAx] sndT z ≐ var 0 := snd_pair _ _
  simp only [back_perm, inst2, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 act h1 (.eqRefl j) h2

private theorem copMultiple_iff {M : PRAModel} {x : M.V} {M₀ X t l : PTm 1}
    (hM₀ : le one M₀ ∈ theory M x)
    (hl : lt l (one * X) ∈ theory M x) :
    multiple M x (copMulTable M₀ X) (one * X) t l ↔
      (le (copSizeVal l M₀) X ∈ theory M x ∧
        dvd (succ (succ (copPrimeVal t M₀))) (copSizeVal l M₀) ∈ theory M x) := by
  constructor
  · rintro ⟨m, _, heq⟩
    rw [copMulTable_at] at heq
    have hlt : lt (copMulVal t m M₀ X) (one * X) ∈ theory M x := by
      ipra_derive [heq, hl]; exact lt_congr heq.eqSymm (.eqRefl _) hl
    have hle_prod := (copMulVal_in_range_iff hM₀).mp hlt
    have hrb : (copSizeVal l M₀ ≐ succ (succ (copPrimeVal t M₀)) * copSizeVal m M₀) ∈ theory M x := by
      ipra_derive [hM₀, heq, hle_prod]
      exact (copSizeVal_congr heq.eqSymm).eqTrans (copMulVal_readback hM₀ hle_prod)
    refine ⟨?_, ?_⟩
    · ipra_derive [hrb, hle_prod]; exact le_congr hrb.eqSymm (.eqRefl X) hle_prod
    · ipra_derive [hrb]; exact dvd_of_multiple hrb
  · rintro ⟨hlX, hdiv⟩
    let p := succ (succ (copPrimeVal t M₀))
    let u := copSizeVal l M₀
    let m₀ := quo u p
    have hm₀_spec : (le one m₀ ⋏ lt m₀ u) ∈ theory M x := by
      ipra_derive [hdiv]
      exact le_quo_of_prime_mul_cr (Common.succ_le_succ (Common.one_le_succ _)) hdiv copSizeVal_pos
    have hm₀_pos := (mem_and_iff.mp hm₀_spec).1
    have hfac : (u ≐ p * m₀) ∈ theory M x := by ipra_derive [hdiv]; exact factor_of_dvd hdiv
    have hm₀_cop : (gcd m₀ M₀ ≐ one) ∈ theory M x := by
      ipra_derive [hM₀, hfac]
      exact DiophantineNumberTheory.Coprime.coprime_factor_right
        ((Gcd.congrGcd hfac.eqSymm (.eqRefl M₀)).eqTrans (copSizeVal_coprime hM₀))
    let k := FilteredEnumeration.rank copSizePred (pred m₀) M₀
    have hk_val : (copSizeVal k M₀ ≐ m₀) ∈ theory M x := by
      ipra_derive [hM₀, hm₀_pos, hm₀_cop]
      exact copSizeVal_of_coprime hM₀ hm₀_pos hm₀_cop
    have hprod_eq : (p * copSizeVal k M₀ ≐ u) ∈ theory M x := by
      ipra_derive [hk_val, hfac]; exact (congrMul (.eqRefl p) hk_val).eqTrans hfac.eqSymm
    have hprod_le : le (p * copSizeVal k M₀) X ∈ theory M x := by
      ipra_derive [hprod_eq, hlX]; exact le_congr hprod_eq.eqSymm (.eqRefl X) hlX
    have hk_lt : lt k (one * X) ∈ theory M x := by
      ipra_derive [hM₀, hk_val, hprod_le, hm₀_spec, hlX]
      have hm_le_X : _ ⊢[PRAAx] le m₀ X := le_trans (le_trans (le_succ_self m₀) hm₀_spec.andE₂) hlX
      have hk_le_pred : [le one M₀, copSizeVal k M₀ ≐ m₀, le (p * copSizeVal k M₀) X,
          le one m₀ ⋏ lt m₀ u, le u X] ⊢[PRAAx] le k (pred m₀) :=
        copSizeCount_le_self (pred m₀) M₀
      have hm_lt_X : [le one M₀, copSizeVal k M₀ ≐ m₀, le (p * copSizeVal k M₀) X,
          le one m₀ ⋏ lt m₀ u, le u X] ⊢[PRAAx] lt (pred m₀) X :=
        le_congr (succ_pred_of_pos_cr hm₀_spec.andE₁).eqSymm (.eqRefl X) hm_le_X
      exact lt_congr (.eqRefl k) (one_mul X).eqSymm (lt_of_le_of_lt hk_le_pred hm_lt_X)
    refine ⟨k, hk_lt, ?_⟩
    rw [copMulTable_at]
    ipra_derive [hM₀, hprod_le, hprod_eq]
    have h1 := copMulVal_of_le hprod_le
    have h2 : _ ⊢[PRAAx]
        FilteredEnumeration.rank copSizePred (pred (p * copSizeVal k M₀)) M₀ ≐
          FilteredEnumeration.rank copSizePred (pred u) M₀ :=
      rank_congr_cr copSizePred (congrPred hprod_eq) (.eqRefl M₀)
    exact h1.eqTrans (h2.eqTrans (copSizeVal_rank hM₀))

theorem periodicCoprimeAction.copProductTable {M : PRAModel} {x : M.V}
    {act : PTm 3} {W : PTm 2} {M₀ r X N : PTm 1}
    (h : periodicCoprimeAction M x act W M₀ r)
    (hX : le one X ∈ theory M x) :
    productTable M x (copPrimeTable M₀) W (copSizeTable M₀) (copActionTable act M₀)
      (copMulTable M₀ X) N (copPrimeCount (pred X) M₀) r (one * X) (copSizeCount X M₀) X zero := by
  have hM₀ := h.mod_pos
  have hr := h.rank_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ipra_derive []
    exact le_trans (copSizeCount_le_self X M₀) (le_of_eq_cr (one_mul X).eqSymm)
  · intro l j _ hj
    rw [copActionTable_at]
    exact h.range (copSizeVal l M₀) j (by ipra_derive [hM₀]; exact copSizeVal_coprime hM₀) hj
  · ipra_derive [hM₀, hX]
    exact lt_copSizeCount_of_le hM₀ (le_congr (copSizeVal_zero hM₀).eqSymm (.eqRefl X) hX)
  · rw [copSizeTable_at]
    ipra_derive [hM₀]
    exact copSizeVal_zero hM₀
  · intro j hj
    rw [copActionTable_at]
    have h0 := h.one_fixes j hj
    ipra_derive [hM₀, h0]
    exact (congrInst3 act (copSizeVal_zero hM₀) (.eqRefl j) (.eqRefl (var 0))).eqTrans h0
  · intro l hl hne
    let u := copSizeVal l M₀
    have hu_le_X : le u X ∈ theory M x := by
      ipra_derive [hM₀, hl]; exact le_of_lt_copSizeCount hM₀ hl
    have hu_gt1 : (u ≐ succ (succ (pred (pred u)))) ∈ theory M x := by
      have hpos : le one l ∈ theory M x := by
        have hnot0 := mem_neg_iff.mpr hne
        ipra_derive [hnot0]
        exact .orE (zero_or_succ l)
          (.botE _ (hnot0.wk.impE Prf.hyp0))
          (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _))
      ipra_derive [hM₀, hpos]
      have h2u : _ ⊢[PRAAx] le two u := le_trans (Common.succ_le_succ hpos) (le_copSizeVal hM₀)
      have hp1 : _ ⊢[PRAAx] succ (pred u) ≐ u := succ_pred_of_pos_cr (le_trans (le_succ_self one) h2u)
      have hpu : _ ⊢[PRAAx] le one (pred u) :=
        le_of_succ_le_succ_cr (le_congr (.eqRefl two) hp1.eqSymm h2u)
      exact ((congrSucc (succ_pred_of_pos_cr hpu)).eqTrans hp1).eqSymm
    let q := lpf u
    have hq_spec : (prime q ⋏ dvd q u ⋏ le q u) ∈ theory M x := by
      ipra_derive [hu_gt1]
      have hlpf_eq : _ ⊢[PRAAx] lpf (succ (succ (pred (pred u)))) ≐ lpf u :=
        congrSucc (congrSucc (congrAp2 (Search.muF Primes.lpfBody) hu_gt1.eqSymm hu_gt1.eqSymm))
      exact .andI (prime_congr hlpf_eq (lpf_prime (pred (pred u))))
        (.andI (dvd_congr hu_gt1.eqSymm (dvd_congr_left hlpf_eq (lpf_dvd (pred (pred u))).andE₁))
          (le_congr hlpf_eq hu_gt1.eqSymm (lpf_dvd (pred (pred u))).andE₂))
    have hq_p := (mem_and_iff.mp hq_spec).1
    have hq_dvd := (mem_and_iff.mp (mem_and_iff.mp hq_spec).2).1
    have hq_le := (mem_and_iff.mp (mem_and_iff.mp hq_spec).2).2
    have hq_cop : (gcd q M₀ ≐ one) ∈ theory M x := by
      ipra_derive [hM₀, hq_dvd]
      exact Gcd.coprime_divisors (copSizeVal_coprime hM₀) hq_dvd (dvd_refl M₀)
    let t := FilteredEnumeration.rank copPrimePred (monus q two) M₀
    have ht_lt : lt t (copPrimeCount (pred X) M₀) ∈ theory M x := by
      ipra_derive [hM₀, hq_p, hq_cop, hq_le, hu_le_X, hX]
      have hval := copPrimeVal_of_coprime_prime hM₀ hq_p hq_cop
      have hq_le_X : _ ⊢[PRAAx] le q X := le_trans hq_le hu_le_X
      have hm_lt_predX : [le one M₀, prime q, gcd q M₀ ≐ one, le q u, le u X, le one X] ⊢[PRAAx]
          lt (monus q two) (pred X) :=
        le_of_succ_le_succ_cr
          (le_congr (prime_eq_succ_succ hq_p) (succ_pred_of_pos_cr hX).eqSymm hq_le_X)
      exact lt_copPrimeCount_of_lt hM₀ (lt_congr hval.eqSymm (.eqRefl _) hm_lt_predX)
    have hval_eq : (succ (succ (copPrimeVal t M₀)) ≐ q) ∈ theory M x := by
      ipra_derive [hM₀, hq_p, hq_cop]
      exact (congrSucc (congrSucc (copPrimeVal_of_coprime_prime hM₀ hq_p hq_cop))).eqTrans
        (prime_eq_succ_succ hq_p).eqSymm
    have hl_lt_X : lt l (one * X) ∈ theory M x := by
      ipra_derive [hl]
      exact lt_of_lt_of_le hl (le_trans (copSizeCount_le_self X M₀) (le_of_eq_cr (one_mul X).eqSymm))
    have hdiv_t : dvd (succ (succ (copPrimeVal t M₀))) u ∈ theory M x := by
      ipra_derive [hval_eq, hq_dvd]; exact dvd_congr_left hval_eq.eqSymm hq_dvd
    exact ⟨t, ht_lt, (copMultiple_iff hM₀ hl_lt_X).mpr ⟨hu_le_X, hdiv_t⟩⟩
  · intro t _
    let p := succ (succ (copPrimeVal t M₀))
    let b := pw p (pred (phi M₀))
    let p_perm : PTm 2 := inst3 act (fstT (fstT (var 1))) (var 0) (sndT (var 1))
    let back_perm : PTm 2 := inst3 act (sndT (fstT (var 1))) (var 0) (sndT (var 1))
    let z : PTm 1 := pairT (pairT p b) (var 0)
    have hp_spec : (prime p ⋏ (gcd p M₀ ≐ one)) ∈ theory M x := by
      ipra_derive [hM₀]; exact copPrimeVal_spec hM₀
    have hp_p := (mem_and_iff.mp hp_spec).1
    have hp_cop := (mem_and_iff.mp hp_spec).2
    have hb_cop : (gcd b M₀ ≐ one) ∈ theory M x := by
      ipra_derive [hp_cop]
      exact DiophantineNumberTheory.Coprime.coprime_pow_left hp_cop (pred (phi M₀))
    have hpb_rem : (rem (p * b) M₀ ≐ rem one M₀) ∈ theory M x := by
      ipra_derive [hM₀, hp_cop]; exact mul_pow_pred_phi_rem hM₀ hp_cop
    have hbp_rem : (rem (b * p) M₀ ≐ rem one M₀) ∈ theory M x := by
      ipra_derive [hM₀, hp_cop]; exact pow_pred_phi_mul_rem hM₀ hp_cop
    have hperm : permutes p_perm back_perm r z ∈ theory M x := by
      unfold permutes GaussianRationalPermutationSum.boundedRange
        GaussianRationalPermutationSum.inverseLaw
      have hr1 : Fm.all (lt (var 0) (Syn.shift r) ⟶
          lt (inst2 p_perm (var 0) (Syn.shift z)) (Syn.shift r)) ∈ theory M x := by
        refine (bounded_iff M x _ ?_ r).mpr ?_
        · exact trivial
        intro j hj
        simp only [subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
        have hpa := h.range p j hp_cop hj
        ipra_derive [hpa]
        exact lt_congr (copAction_perm_at act j p b).eqSymm (.eqRefl r) hpa
      have hr2 : Fm.all (lt (var 0) (Syn.shift r) ⟶
          lt (inst2 back_perm (var 0) (Syn.shift z)) (Syn.shift r)) ∈ theory M x := by
        refine (bounded_iff M x _ ?_ r).mpr ?_
        · exact trivial
        intro j hj
        simp only [subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
        have hba := h.range b j hb_cop hj
        ipra_derive [hba]
        exact lt_congr (copAction_back_at act j p b).eqSymm (.eqRefl r) hba
      have hi1 : Fm.all (lt (var 0) (Syn.shift r) ⟶
          (inst2 back_perm (inst2 p_perm (var 0) (Syn.shift z)) (Syn.shift z) ≐ var 0)) ∈
          theory M x := by
        refine (bounded_iff M x _ ?_ r).mpr ?_
        · exact trivial
        intro j hj
        simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
        have hhom := h.hom b p j hb_cop hp_cop hj
        have hrem := act_congr_rem h hj hbp_rem
        have h1 := h.one_fixes j hj
        ipra_derive [hhom, hrem, h1]
        have he1 := copAction_perm_at (Δ := [inst3 act (b * p) j (var 0) ≐ inst3 act b (inst3 act p j (var 0)) (var 0),
          inst3 act (b * p) j (var 0) ≐ inst3 act one j (var 0),
          inst3 act one j (var 0) ≐ j]) act j p b
        have he2 := copAction_back_at (Δ := [inst3 act (b * p) j (var 0) ≐ inst3 act b (inst3 act p j (var 0)) (var 0),
          inst3 act (b * p) j (var 0) ≐ inst3 act one j (var 0),
          inst3 act one j (var 0) ≐ j]) act (inst3 act p j (var 0)) p b
        exact (congrInst2 back_perm he1 (.eqRefl z)).eqTrans
          (he2.eqTrans (hhom.eqSymm.eqTrans (hrem.eqTrans h1)))
      have hi2 : Fm.all (lt (var 0) (Syn.shift r) ⟶
          (inst2 p_perm (inst2 back_perm (var 0) (Syn.shift z)) (Syn.shift z) ≐ var 0)) ∈
          theory M x := by
        refine (bounded_iff M x _ ?_ r).mpr ?_
        · exact trivial
        intro j hj
        simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
        have hhom := h.hom p b j hp_cop hb_cop hj
        have hrem := act_congr_rem h hj hpb_rem
        have h1 := h.one_fixes j hj
        ipra_derive [hhom, hrem, h1]
        have he1 := copAction_back_at (Δ := [inst3 act (p * b) j (var 0) ≐ inst3 act p (inst3 act b j (var 0)) (var 0),
          inst3 act (p * b) j (var 0) ≐ inst3 act one j (var 0),
          inst3 act one j (var 0) ≐ j]) act j p b
        have he2 := copAction_perm_at (Δ := [inst3 act (p * b) j (var 0) ≐ inst3 act p (inst3 act b j (var 0)) (var 0),
          inst3 act (p * b) j (var 0) ≐ inst3 act one j (var 0),
          inst3 act one j (var 0) ≐ j]) act (inst3 act b j (var 0)) p b
        exact (congrInst2 p_perm he1 (.eqRefl z)).eqTrans
          (he2.eqTrans (hhom.eqSymm.eqTrans (hrem.eqTrans h1)))
      ipra_derive [hr1, hr2, hi1, hi2]
      exact .andI hr1 (.andI hr2 (.andI hi1 hi2))
    refine ⟨p_perm, back_perm, z, hperm, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c _ _ ha_hit heq
        rw [copMulTable_at] at ha_hit
        rw [copMulTable_at, copMulTable_at] at heq
        have ha_le := (copMulVal_in_range_iff hM₀).mp ha_hit
        have hc_lt : lt (copMulVal t c M₀ X) (one * X) ∈ theory M x := by
          ipra_derive [heq, ha_hit]; exact lt_congr heq (.eqRefl _) ha_hit
        have hc_le := (copMulVal_in_range_iff hM₀).mp hc_lt
        ipra_derive [hM₀, hp_p, ha_le, hc_le, heq]
        have hmul_eq := (copMulVal_readback hM₀ ha_le).eqSymm.eqTrans
          ((copSizeVal_congr heq).eqTrans (copMulVal_readback hM₀ hc_le))
        exact copSizeVal_inj hM₀ (mul_eq_cancel_at (prime_eq_succ_pred hp_p) hmul_eq)
      · intro l _ hhit
        rw [copMulTable_at] at hhit
        have hprod_le := (copMulVal_in_range_iff hM₀).mp hhit
        refine ⟨?_, ?_⟩
        · ipra_derive [hM₀, hprod_le]
          have hl_le : [le one M₀, le (p * copSizeVal l M₀) X] ⊢[PRAAx]
              le (copSizeVal l M₀) (p * copSizeVal l M₀) :=
            le_congr (one_mul (copSizeVal l M₀)) (.eqRefl _)
              (mul_le_mul_right _ (Common.one_le_succ _))
          exact lt_copSizeCount_of_le hM₀ (le_trans hl_le hprod_le)
        · rw [copMulTable_at]
          ipra_derive [hM₀, hprod_le]
          exact lt_copSizeCount_of_le hM₀
            (le_congr (copMulVal_readback hM₀ hprod_le).eqSymm (.eqRefl X) hprod_le)
      · intro l _ hhit
        rw [copMulTable_at] at hhit ⊢
        rw [copSizeTable_at, copSizeTable_at, copPrimeTable_at]
        have hprod_le := (copMulVal_in_range_iff hM₀).mp hhit
        ipra_derive [hM₀, hprod_le]
        exact copMulVal_readback hM₀ hprod_le
      · intro l _ hmiss
        rw [copMulTable_at] at hmiss
        rw [copSizeTable_at, copPrimeTable_at]
        have hgt : lt X (p * copSizeVal l M₀) ∈ theory M x := by
          rcases mem_or_iff.mp
            (of_derivation (M := M) (x := x) .nil (lt_or_le X (p * copSizeVal l M₀)))
            with hgt | hle
          · exact hgt
          · exact False.elim (hmiss ((copMulVal_in_range_iff hM₀).mpr hle))
        ipra_derive [hgt]
        exact le_trans (le_succ_self X) hgt
      · intro l i hl hi hhit
        rw [copMulTable_at] at hhit ⊢
        have hprod_le := (copMulVal_in_range_iff hM₀).mp hhit
        have hrb : (copSizeVal (copMulVal t l M₀ X) M₀ ≐ p * copSizeVal l M₀) ∈ theory M x := by
          ipra_derive [hM₀, hprod_le]; exact copMulVal_readback hM₀ hprod_le
        have hhit_m : lt (copMulVal t l M₀ X) (one * X) ∈ theory M x := hhit
        rw [copMultiple_iff hM₀ hhit_m, copMultiple_iff hM₀ hl]
        have hpi_lt : lt (succ (succ (copPrimeVal i M₀))) p ∈ theory M x := by
          ipra_derive [hM₀, hi]
          exact Common.succ_le_succ (Common.succ_le_succ (copPrimeVal_strict hM₀ hi))
        have hpi_p : prime (succ (succ (copPrimeVal i M₀))) ∈ theory M x := by
          ipra_derive [hM₀]; exact (copPrimeVal_spec hM₀).andE₁
        have hl_le_X : le (copSizeVal l M₀) X ∈ theory M x := by
          ipra_derive [hprod_le]
          exact le_trans (le_congr (one_mul (copSizeVal l M₀)) (.eqRefl _)
            (mul_le_mul_right _ (Common.one_le_succ _))) hprod_le
        have hmul_le_X : le (copSizeVal (copMulVal t l M₀ X) M₀) X ∈ theory M x := by
          ipra_derive [hrb, hprod_le]; exact le_congr hrb.eqSymm (.eqRefl X) hprod_le
        constructor
        · rintro ⟨_, hdv⟩
          refine ⟨hl_le_X, ?_⟩
          ipra_derive [hrb, hdv, hpi_p, hp_p, hpi_lt]
          exact Gcd.gauss
            (Gcd.gcd_distinct_primes hpi_p hp_p (Common.ne_of_lt hpi_lt))
            (dvd_congr hrb hdv)
        · rintro ⟨_, hdv⟩
          refine ⟨hmul_le_X, ?_⟩
          ipra_derive [hrb, hdv]
          exact dvd_congr hrb.eqSymm
            (dvd_congr (mul_comm _ _) (dvd_mul_all p hdv))
      · intro l j _ hj hhit
        rw [copActionTable_at, copActionTable_at, copMulTable_at]
        rw [copMulTable_at] at hhit
        have hprod_le := (copMulVal_in_range_iff hM₀).mp hhit
        have hrb : (copSizeVal (copMulVal t l M₀ X) M₀ ≐ p * copSizeVal l M₀) ∈ theory M x := by
          ipra_derive [hM₀, hprod_le]; exact copMulVal_readback hM₀ hprod_le
        have hu_cop : (gcd (copSizeVal l M₀) M₀ ≐ one) ∈ theory M x := by
          ipra_derive [hM₀]; exact copSizeVal_coprime hM₀
        have hhom := h.hom p (copSizeVal l M₀) j hp_cop hu_cop hj
        ipra_derive [hrb, hhom]
        exact (congrInst3 act hrb (.eqRefl j) (.eqRefl (var 0))).eqTrans
          (hhom.eqTrans (copAction_perm_at act _ p b).eqSymm)
    · intro _ hsel
      refine (bounded_iff M x _ ?_ r).mpr ?_
      · exact trivial
      intro j hj
      simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      have hfix := h.selected_fixes t j hj hsel
      ipra_derive [hfix]
      exact (copAction_perm_at act j p b).eqTrans hfix

private theorem eqb_le_succ_split {a w : PTm n} :
    Γ ⊢[PRAAx] eqb (monus a (succ w)) zero ≐
      eqb (monus a w) zero + eqb a (succ w) := by
  refine .orE (lt_or_le w a) ?_ ?_
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · have hne_sw : (lt (succ w) a :: lt w a :: Γ) ⊢[PRAAx] neg (monus a (succ w) ≐ zero) :=
        .impI (le_lt_absurd _ Prf.hyp0 Prf.hyp1)
      have hne_w : (lt (succ w) a :: lt w a :: Γ) ⊢[PRAAx] neg (monus a w ≐ zero) :=
        .impI (le_lt_absurd _ Prf.hyp0 Prf.hyp2)
      have hne_eq : (lt (succ w) a :: lt w a :: Γ) ⊢[PRAAx] neg (a ≐ succ w) :=
        .impI (le_lt_absurd _ (le_of_eq_cr Prf.hyp0) Prf.hyp1)
      exact (eqb_of_ne hne_sw).eqTrans
        (((add_zero zero).eqSymm).eqTrans
          (congrAdd (eqb_of_ne hne_w).eqSymm (eqb_of_ne hne_eq).eqSymm))
    · have hle_sw : ((succ w ≐ a) :: lt w a :: Γ) ⊢[PRAAx] le a (succ w) :=
        le_of_eq_cr Prf.hyp0.eqSymm
      have hne_w : ((succ w ≐ a) :: lt w a :: Γ) ⊢[PRAAx] neg (monus a w ≐ zero) :=
        .impI (le_lt_absurd _ Prf.hyp0 Prf.hyp2)
      exact (eqb_of_eq hle_sw).eqTrans
        (((zero_add one).eqSymm).eqTrans
          (congrAdd (eqb_of_ne hne_w).eqSymm (eqb_of_eq Prf.hyp0.eqSymm).eqSymm))
  · have hle_sw : (le a w :: Γ) ⊢[PRAAx] le a (succ w) := le_trans Prf.hyp0 (le_succ_self w)
    have hne_eq : (le a w :: Γ) ⊢[PRAAx] neg (a ≐ succ w) :=
      .impI (le_lt_absurd _ (le_congr Prf.hyp0 (.eqRefl w) Prf.hyp1) (le_refl (succ w)))
    exact (eqb_of_eq hle_sw).eqTrans
      (((add_zero one).eqSymm).eqTrans
        (congrAdd (eqb_of_eq Prf.hyp0).eqSymm (eqb_of_ne hne_eq).eqSymm))

private theorem count_eq_periodFiber_sum {M : PRAModel} {x : M.V}
    (act : PTm 3) (M₀ : PTm 1) {X i j v : PTm 1}
    (hM₀ : le one M₀ ∈ theory M x) (hv : le v X ∈ theory M x) :
    (ReciprocalThreshold.count (indicator (labelColumn (copActionTable act M₀) j) i)
        (copSizeTable M₀) (copSizeCount X M₀) (var 0) v ≐
      ap2 (sumF (copPeriodFiber act M₀ i j)) v (var 0)) ∈ theory M x := by
  let a := indicator (labelColumn (copActionTable act M₀) j) i
  let K := copSizeCount X M₀
  let u := copSizeTable M₀
  let F := copPeriodFiber act M₀ i j
  have hstep_sum (w : PTm 1) (hw : lt w X ∈ theory M x) :
      (ReciprocalThreshold.count a u K (var 0) (succ w) ≐
        ReciprocalThreshold.count a u K (var 0) w + inst2 F w (var 0)) ∈ theory M x := by
    let hitB : PTm 2 := rowB (ReciprocalThreshold.hits a u)
    let hitAtW : PTm 2 := inst2 hitB (var 0) (pairT (Syn.subst ![var 1] w) (var 1))
    let eqRow : PTm 2 := a * eqb u (succ (Syn.subst ![var 1] w))
    have hrow_eq (l : PTm 1) : inst2 eqRow l (var 0) =
        inst2 a l (var 0) * eqb (inst2 u l (var 0)) (succ w) := by
      simp only [eqRow, inst2, PTm.subst_mul, subst_eqb, PTm.subst_succ, subst_lift2]
    have hhitAt_eq (l : PTm 1) : inst2 hitAtW l (var 0) = inst2 hitB l (pairT w (var 0)) := by
      unfold hitAtW
      rw [inst2, subst_inst2]
      simp only [subst_pairT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_lift2]
    have hsplit : Fm.all (lt (var 0) (Syn.shift K) ⟶
        (inst2 hitB (var 0) (Syn.shift (pairT (succ w) (var 0))) ≐
          inst2 (addBody hitAtW eqRow) (var 0) (Syn.shift (var 0)))) ∈ theory M x := by
      refine (bounded_iff M x _ ?_ K).mpr ?_
      · exact trivial
      intro l _
      simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      rw [inst2_addBody, hhitAt_eq, hrow_eq]
      ipra_derive []
      have h1 := ReciprocalThreshold.hit_at (Γ := []) a u (succ w) l (var 0)
      have h2 := ReciprocalThreshold.hit_at (Γ := []) a u w l (var 0)
      have hsp := eqb_le_succ_split (Γ := []) (a := inst2 u l (var 0)) (w := w)
      exact h1.eqTrans ((congrMul (.eqRefl _) hsp).eqTrans
        ((mul_add _ _ _).eqTrans (congrAdd h2.eqSymm (.eqRefl _))))
    have hlayer : (ap2 (sumF eqRow) K (var 0) ≐ inst2 F w (var 0)) ∈ theory M x := by
      by_cases hcop : (gcd (succ w) M₀ ≐ one) ∈ theory M x
      · let l₀ := FilteredEnumeration.rank copSizePred w M₀
        have hl₀_val : (copSizeVal l₀ M₀ ≐ succ w) ∈ theory M x := by
          ipra_derive [hM₀, hcop]
          exact (copSizeVal_congr (rank_congr_cr copSizePred (pred_succ w).eqSymm (.eqRefl M₀))).eqTrans
            (copSizeVal_of_coprime (u := succ w) hM₀ (Common.one_le_succ w) hcop)
        have hl₀_lt : lt l₀ K ∈ theory M x := by
          ipra_derive [hM₀, hl₀_val, hw]
          exact lt_copSizeCount_of_le hM₀ (le_congr hl₀_val.eqSymm (.eqRefl X) hw)
        have hdel : Fm.all (lt (var 0) (Syn.shift K) ⟶
            (inst2 eqRow (var 0) (Syn.shift (var 0)) ≐
              inst2 (dB a) (var 0) (Syn.shift (pairT l₀ (var 0))))) ∈ theory M x := by
          refine (bounded_iff M x _ ?_ K).mpr ?_
          · exact trivial
          intro l _
          simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
          rw [hrow_eq]
          by_cases heq : (l ≐ l₀) ∈ theory M x
          · have hu_eq : (inst2 u l (var 0) ≐ succ w) ∈ theory M x := by
              rw [copSizeTable_at]
              ipra_derive [heq, hl₀_val]
              exact (copSizeVal_congr heq).eqTrans hl₀_val
            ipra_derive [heq, hu_eq]
            have h1 := (congrMul (.eqRefl (inst2 a l (var 0))) (eqb_of_eq hu_eq)).eqTrans
              (Common.mul_one_right _)
            have h2 := (delta_at a l₀ l (var 0)).eqTrans
              ((congrMul (eqb_of_eq heq.eqSymm) (.eqRefl (inst2 a l (var 0)))).eqTrans
                (one_mul _))
            exact h1.eqTrans h2.eqSymm
          · have hne1 : neg (inst2 u l (var 0) ≐ succ w) ∈ theory M x := by
              refine mem_neg_iff.mpr fun hu_eq => heq ?_
              rw [copSizeTable_at] at hu_eq
              ipra_derive [hM₀, hu_eq, hl₀_val]
              exact copSizeVal_inj hM₀ (hu_eq.eqTrans hl₀_val.eqSymm)
            have hne2 : neg (l₀ ≐ l) ∈ theory M x :=
              mem_neg_iff.mpr fun h => heq (by ipra_derive [h]; exact h.eqSymm)
            ipra_derive [hne1, hne2]
            have h1 := (congrMul (.eqRefl (inst2 a l (var 0))) (eqb_of_ne hne1)).eqTrans (mul_zero _)
            have h2 := (delta_at a l₀ l (var 0)).eqTrans
              ((congrMul (eqb_of_ne hne2) (.eqRefl (inst2 a l (var 0)))).eqTrans (zero_mul _))
            exact h1.eqTrans h2.eqSymm
        ipra_derive [hdel, hl₀_lt, hl₀_val, hcop]
        have hsd := (sum_congr_bounded eqRow (dB a) (var 0) (pairT l₀ (var 0)) K hdel).eqTrans
          (sum_delta a (x := var 0) hl₀_lt)
        have ha_eq : inst2 a l₀ (var 0) = eqb (inst3 act (copSizeVal l₀ M₀) j (var 0)) i := by
          simp only [a, BinaryDamping.indicator_at, label_column_at, copActionTable_at]
        rw [copPeriodFiber_at]
        rw [ha_eq] at hsd
        have hval_act := congrInst3 act hl₀_val (.eqRefl j) (.eqRefl (var 0))
        exact hsd.eqTrans ((Common.congrEqb hval_act (.eqRefl i)).eqTrans
          ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq hcop).eqSymm (.eqRefl _))))
      · have hncop : neg (gcd (succ w) M₀ ≐ one) ∈ theory M x := mem_neg_iff.mpr hcop
        have hzero : Fm.all (lt (var 0) (Syn.shift K) ⟶
            (inst2 eqRow (var 0) (Syn.shift (var 0)) ≐ zero)) ∈ theory M x := by
          refine (bounded_iff M x _ ?_ K).mpr ?_
          · exact trivial
          intro l _
          simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
            ConciseIPRA.PTm.subst_zero]
          rw [hrow_eq]
          have hne : neg (inst2 u l (var 0) ≐ succ w) ∈ theory M x := by
            refine mem_neg_iff.mpr fun hu_eq => hcop ?_
            rw [copSizeTable_at] at hu_eq
            ipra_derive [hM₀, hu_eq]
            exact (Gcd.congrGcd hu_eq.eqSymm (.eqRefl M₀)).eqTrans (copSizeVal_coprime hM₀)
          ipra_derive [hne]
          exact (congrMul (.eqRefl (inst2 a l (var 0))) (eqb_of_ne hne)).eqTrans (mul_zero _)
        ipra_derive [hzero, hncop]
        rw [copPeriodFiber_at]
        exact (sum_zero_of_bounded eqRow (var 0) K hzero).eqTrans
          ((congrMul (eqb_of_ne hncop) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
    have hhit_eq : (ap2 (sumF hitAtW) K (var 0) ≐ ReciprocalThreshold.count a u K (var 0) w) ∈
        theory M x := by
      have hall : Fm.all (lt (var 0) (Syn.shift K) ⟶
          (inst2 hitAtW (var 0) (Syn.shift (var 0)) ≐
            inst2 hitB (var 0) (Syn.shift (pairT w (var 0))))) ∈ theory M x := by
        refine (bounded_iff M x _ ?_ K).mpr ?_
        · exact trivial
        intro l _
        simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        rw [hhitAt_eq]
        exact of_derivation (M := M) (x := x) .nil (.eqRefl _)
      ipra_derive [hall]
      exact (sum_congr_bounded hitAtW hitB (var 0) (pairT w (var 0)) K hall).eqTrans
        (ReciprocalThreshold.count_sum a u K (var 0) w).eqSymm
    ipra_derive [hsplit, hlayer, hhit_eq]
    exact (ReciprocalThreshold.count_sum a u K (var 0) (succ w)).eqTrans
      ((sum_congr_bounded hitB (addBody hitAtW eqRow)
          (pairT (succ w) (var 0)) (var 0) K hsplit).eqTrans
        ((sum_add hitAtW eqRow K (var 0)).eqTrans (congrAdd hhit_eq hlayer)))
  by_contra hfail
  let badB : PTm 2 :=
    monus one (eqb (ReciprocalThreshold.count a u (Syn.subst ![var 1] K) (var 1) (var 0))
                   (ap2 (sumF F) (var 0) (var 1)))
  have hbadB_at (u₀ : PTm 1) : inst2 badB u₀ (var 0) =
      monus one (eqb (ReciprocalThreshold.count a u K (var 0) u₀) (ap2 (sumF F) u₀ (var 0))) := by
    unfold badB
    rw [inst2]
    simp only [PTm.subst_monus, subst_eqb, ReciprocalThreshold.subst_count,
      subst_ap2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_lift2]
  have hex : (BoundedReflection.exB badB (succ v) (var 0) ≐ one) ∈ theory M x := by
    ipra_derive [hne := mem_neg_iff.mpr hfail]
    refine BoundedReflection.ex_intro badB ?_ (le_refl (succ v))
    rw [hbadB_at v]
    exact .impI (BoundedReflection.one_ne_zero _
      (((congrMonus (.eqRefl one) (eqb_of_ne hne.wk)).eqTrans (monus_zero one)).eqSymm.eqTrans Prf.hyp0))
  let w := BoundedReflection.wit badB (succ v) (var 0)
  have hw_spec : (lt w (succ v) ⋏ neg (inst2 badB w (var 0) ≐ zero)) ∈ theory M x := by
    ipra_derive [hex]; exact BoundedReflection.ex_elim badB hex
  have hw_le_v := (mem_and_iff.mp hw_spec).1
  have hw_bad := (mem_and_iff.mp hw_spec).2
  have hw_ne : (ReciprocalThreshold.count a u K (var 0) w ≐ ap2 (sumF F) w (var 0)) ∉ theory M x := by
    intro heq
    rw [hbadB_at w] at hw_bad
    exact (show Fm.bot ∈ theory M x from by
      ipra_derive [hw_bad, heq]
      exact hw_bad.impE ((congrMonus (.eqRefl one) (eqb_of_eq heq)).eqTrans (monus_self one)))
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (zero_or_succ w)) with h0 | hs
  · have hbase : (ReciprocalThreshold.count a u K (var 0) zero ≐ ap2 (sumF F) zero (var 0)) ∈ theory M x := by
      have hz : Fm.all (lt (var 0) (Syn.shift K) ⟶
          (inst2 (rowB (ReciprocalThreshold.hits a u)) (var 0) (Syn.shift (pairT zero (var 0))) ≐ zero)) ∈ theory M x := by
        refine (bounded_iff M x _ ?_ K).mpr ?_
        · exact trivial
        intro l _
        simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
        ipra_derive []
        have hpos : ([] : List (Fm PTm 1)) ⊢[PRAAx] le one (inst2 u l (var 0)) := by
          rw [copSizeTable_at]; exact copSizeVal_pos
        have hne0 : ([] : List (Fm PTm 1)) ⊢[PRAAx] neg (monus (inst2 u l (var 0)) zero ≐ zero) :=
          .impI (le_lt_absurd _ (le_congr (.eqRefl one) ((monus_zero _).eqSymm.eqTrans Prf.hyp0) hpos.wk) (le_refl one))
        exact (ReciprocalThreshold.hit_at a u zero l (var 0)).eqTrans
          ((congrMul (.eqRefl _) (eqb_of_ne hne0)).eqTrans (mul_zero _))
      ipra_derive [hz]
      exact (ReciprocalThreshold.count_sum a u K (var 0) zero).eqTrans
        ((sum_zero_of_bounded _ _ _ hz).eqTrans (sum_zero F (var 0)).eqSymm)
    exact hw_ne (by
      ipra_derive [h0, hbase]
      exact (congrInst2 (oB (ReciprocalThreshold.hits a u)) h0 (.eqRefl (pairT K (var 0)))).eqTrans
        (hbase.eqTrans (congrAp2 (sumF F) h0.eqSymm (.eqRefl (var 0)))))
  · let w' := pred w
    have hw'_lt_w : lt w' w ∈ theory M x := by
      ipra_derive [hs]; exact le_congr (.eqRefl _) hs.eqSymm (le_refl (succ w'))
    have hmin : (inst2 badB w' (var 0) ≐ zero) ∈ theory M x := by
      ipra_derive [hw'_lt_w]; exact BoundedReflection.ex_least badB hw'_lt_w
    have hw'_eq : (ReciprocalThreshold.count a u K (var 0) w' ≐ ap2 (sumF F) w' (var 0)) ∈ theory M x := by
      rw [hbadB_at w'] at hmin
      ipra_derive [hmin]
      refine Common.eq_of_eqb_ne (.impI ?_)
      exact BoundedReflection.one_ne_zero _
        (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans hmin.wk)
    have hw'_lt_X : lt w' X ∈ theory M x := by
      ipra_derive [hs, hw_le_v, hv]
      exact le_trans (le_congr hs (.eqRefl v) (le_of_succ_le_succ_cr hw_le_v)) hv
    have hs_eq := hstep_sum w' hw'_lt_X
    have hF_succ : (ap2 (sumF F) (succ w') (var 0) ≐ ap2 (sumF F) w' (var 0) + inst2 F w' (var 0)) ∈ theory M x := by
      ipra_derive []; exact sum_succ' F w' (var 0)
    exact hw_ne (by
      ipra_derive [hs, hw'_eq, hs_eq, hF_succ]
      exact (congrInst2 (oB (ReciprocalThreshold.hits a u)) hs (.eqRefl (pairT K (var 0)))).eqTrans
        (hs_eq.eqTrans ((congrAdd hw'_eq (.eqRefl _)).eqTrans
          (hF_succ.eqSymm.eqTrans (congrAp2 (sumF F) hs.eqSymm (.eqRefl (var 0)))))))

private theorem sum_periodic_mul (F : PTm 2) (M₀ Q : PTm n) (z : PTm n)
    (hper : Γ ⊢[PRAAx] Fm.all (inst2 F (var 0 + Syn.shift M₀) (Syn.shift z) ≐
      inst2 F (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF F) (M₀ * Q) z ≐ Q * ap2 (sumF F) M₀ z := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF F) (Syn.shift M₀ * var 0) (Syn.shift z) ≐
      var 0 * Syn.shift (ap2 (sumF F) M₀ z)
  have hres : Γ ⊢[PRAAx] P.subst (Syn.inst Q) := by
    refine qfIndUpTo Q trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (congrAp2 (sumF F) (mul_zero M₀) (.eqRefl z)).eqTrans
        ((sum_zero F z).eqTrans (zero_mul _).eqSymm)
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      ipra_enter [_hk]
      let Δ := lt (var 0) (Syn.shift Q) :: P :: Γ.map Fm.shift
      have hadd := sum_add_cr (Γ := Δ) F (Syn.shift M₀ * var 0) (Syn.shift M₀) (Syn.shift z)
      have hper' : Δ ⊢[PRAAx] _ :=
        ((shift_all_per2 hper).wk (ψ := P)).wk (ψ := lt (var 0) (Syn.shift Q))
      have htail : Δ ⊢[PRAAx]
          ap2 (sumF (shiftedBody F)) (Syn.shift M₀) (pairT (Syn.shift M₀ * var 0) (Syn.shift z)) ≐
          ap2 (sumF F) (Syn.shift M₀) (Syn.shift z) := by
        refine sum_congr_bounded _ _ _ _ _ ?_
        ipra_enter [_hi]
        let Δ₂ := lt (var 0) (Syn.shift (Syn.shift M₀)) :: Δ.map Fm.shift
        have hper'' : Δ₂ ⊢[PRAAx] _ := (shift_all_per2 hper').wk
        exact (shiftedBody_at (Γ := Δ₂) F (Syn.shift (Syn.shift M₀) * var 1)
            (var 0) (Syn.shift (Syn.shift z))).eqTrans
          ((congrInst2 F (add_comm _ _) (.eqRefl _)).eqTrans
            (periodic_add_mul_inst2 F (var 0) (Syn.shift (Syn.shift M₀))
              (Syn.shift (Syn.shift z)) (var 1) hper''))
      have hsh : Δ ⊢[PRAAx] ap2 (sumF F) (Syn.shift M₀) (Syn.shift z) ≐
          Syn.shift (ap2 (sumF F) M₀ z) := by
        simp [Syn.shift]
        exact .eqRefl _
      exact (congrAp2 (sumF F) (mul_succ (Syn.shift M₀) (var 0)) (.eqRefl (Syn.shift z))).eqTrans
        (hadd.eqTrans ((congrAdd Prf.hyp1 (htail.eqTrans hsh)).eqTrans
          (succ_mul (var 0) _).eqSymm))
  simpa only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hres

private theorem sum_periodic_diff_le {M : PRAModel} {x : M.V}
    (F G : PTm 2) (M₀ v z : PTm 1)
    (hM₀ : le one M₀ ∈ theory M x)
    (hperF : Fm.all (inst2 F (var 0 + Syn.shift M₀) (Syn.shift z) ≐
      inst2 F (var 0) (Syn.shift z)) ∈ theory M x)
    (hperG : Fm.all (inst2 G (var 0 + Syn.shift M₀) (Syn.shift z) ≐
      inst2 G (var 0) (Syn.shift z)) ∈ theory M x)
    (hle1F : Fm.all (le (inst2 F (var 0) (Syn.shift z)) one) ∈ theory M x)
    (hbal : (ap2 (sumF F) M₀ z ≐ ap2 (sumF G) M₀ z) ∈ theory M x) :
    le (monus (ap2 (sumF F) v z) (ap2 (sumF G) v z)) M₀ ∈ theory M x := by
  ipra_derive [hM₀, hperF, hperG, hle1F, hbal]
  have hdiv : _ ⊢[PRAAx] v ≐ M₀ * quo v M₀ + rem v M₀ :=
    (div_mod_at (x := v) (Common.pos_of_one_le hM₀)).andE₁
  have hrem_le : _ ⊢[PRAAx] le (rem v M₀) M₀ :=
    le_trans (le_succ_self _) (div_mod_at (x := v) (Common.pos_of_one_le hM₀)).andE₂
  have hF_split : _ ⊢[PRAAx] ap2 (sumF F) v z ≐
      quo v M₀ * ap2 (sumF F) M₀ z +
        ap2 (sumF (shiftedBody F)) (rem v M₀) (pairT (M₀ * quo v M₀) z) :=
    (congrAp2 (sumF F) hdiv (.eqRefl z)).eqTrans
      ((sum_add_cr F (M₀ * quo v M₀) (rem v M₀) z).eqTrans
        (congrAdd (sum_periodic_mul F M₀ (quo v M₀) z hperF) (.eqRefl _)))
  have htail_le :=
    sum_le_len_of_le_one (shiftedBody F) (rem v M₀) (pairT (M₀ * quo v M₀) z)
      (.allI (.impI (by
        rw [show Syn.shift (pairT (M₀ * quo v M₀) z) =
            pairT (Syn.shift (M₀ * quo v M₀)) (Syn.shift z) from subst_pairT _ _ _]
        exact le_congr
          (shiftedBody_at F (Syn.shift (M₀ * quo v M₀)) (var 0) (Syn.shift z)).eqSymm
          (.eqRefl one)
          (le1_inst2_at (shift_all_le1 hle1F).wk (Syn.shift (M₀ * quo v M₀) + var 0)))))
  have hG_low : _ ⊢[PRAAx] le (quo v M₀ * ap2 (sumF G) M₀ z) (ap2 (sumF G) v z) :=
    le_congr (sum_periodic_mul G M₀ (quo v M₀) z hperG)
      (congrAp2 (sumF G) hdiv.eqSymm (.eqRefl z))
      (le_congr (.eqRefl _) (sum_add_cr G (M₀ * quo v M₀) (rem v M₀) z).eqSymm
        (le_add_right _ _))
  have hle_sum : _ ⊢[PRAAx] le (ap2 (sumF F) v z) (ap2 (sumF G) v z + M₀) :=
    le_congr hF_split.eqSymm (.eqRefl _)
      (Common.add_le_add (le_congr (congrMul (.eqRefl _) hbal.eqSymm) (.eqRefl _) hG_low)
        (le_trans htail_le hrem_le))
  exact Order.monus_le_of_le_add hle_sum

theorem periodicCoprimeAction.copLabelCountBound {M : PRAModel} {x : M.V}
    {act : PTm 3} {W : PTm 2} {M₀ r X : PTm 1}
    (h : periodicCoprimeAction M x act W M₀ r) :
    labelCountBound M x (copSizeTable M₀) (copActionTable act M₀) r (copSizeCount X M₀) M₀ one := by
  intro i j hi hj
  have hfib_at (k : PTm 1) (m : PTm 2) :
      inst2 (copPeriodFiber act M₀ i k) m (var 1) =
        eqb (gcd (succ m) (Syn.shift M₀)) one *
          eqb (inst3 act (succ m) (Syn.shift k) (var 1)) (Syn.shift i) := by
    unfold copPeriodFiber inst2
    simp only [PTm.subst_mul, subst_eqb, Gcd.subst_gcd, subst_inst3,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [subst_lift2_var1 M₀ m, subst_lift2_var1 k m, subst_lift2_var1 i m]
  have hper (k : PTm 1) (hk : lt k r ∈ theory M x) :
      Fm.all (inst2 (copPeriodFiber act M₀ i k) (var 0 + Syn.shift M₀) (var 1) ≐
        inst2 (copPeriodFiber act M₀ i k) (var 0) (var 1)) ∈ theory M x := by
    have hpa := h.periodic k hk
    ipra_derive [hpa]
    refine .allI ?_
    rw [hfib_at k (var 0 + Syn.shift M₀), hfib_at k (var 0)]
    have hp1 := inst3_per_at (shift_all_per3 (y := var 0) hpa) (succ (var 0))
    exact congrMul
      (Common.congrEqb
        ((Gcd.congrGcd (succ_add (var 0) (Syn.shift M₀)).eqSymm (.eqRefl _)).eqTrans gcd_add_modulus)
        (.eqRefl one))
      (Common.congrEqb
        ((congrInst3 act (succ_add (var 0) (Syn.shift M₀)).eqSymm (.eqRefl _) (.eqRefl _)).eqTrans hp1)
        (.eqRefl _))
  have hle1 (k : PTm 1) :
      Fm.all (le (inst2 (copPeriodFiber act M₀ i k) (var 0) (var 1)) one) ∈ theory M x := by
    ipra_derive []
    ipra_enter []
    simp only [copPeriodFiber, inst2, PTm.subst_mul, subst_eqb, Gcd.subst_gcd, subst_inst3,
      PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact le_congr (.eqRefl _) (one_mul one)
      (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))
  have h0r : lt zero r ∈ theory M x := by ipra_derive [hr := h.rank_pos]; exact hr
  have hbal := h.balanced i j hi hj
  have hbal_sym : (ap2 (sumF (copPeriodFiber act M₀ i zero)) M₀ (var 0) ≐
      ap2 (sumF (copPeriodFiber act M₀ i j)) M₀ (var 0)) ∈ theory M x := by
    ipra_derive [hbal]; exact hbal.eqSymm
  have hpair (k₁ k₂ : PTm 1) (hk₁ : lt k₁ r ∈ theory M x) (hk₂ : lt k₂ r ∈ theory M x)
      (hb : (ap2 (sumF (copPeriodFiber act M₀ i k₁)) M₀ (var 0) ≐
        ap2 (sumF (copPeriodFiber act M₀ i k₂)) M₀ (var 0)) ∈ theory M x) :
      BinaryDamping.powerExcess M x (copSizeTable M₀)
        (indicator (labelColumn (copActionTable act M₀) k₁) i)
        (indicator (labelColumn (copActionTable act M₀) k₂) i)
        (copSizeCount X M₀) M₀ one := by
    intro l hl v _ hlt_u
    rw [copSizeTable_at] at hlt_u
    have hv_le_X : le v X ∈ theory M x := by
      ipra_derive [hM₀ := h.mod_pos, hl, hlt_u]
      exact le_trans (le_trans (le_succ_self v) hlt_u) (le_of_lt_copSizeCount hM₀ hl)
    have hc1 := count_eq_periodFiber_sum act M₀ (i := i) (j := k₁) h.mod_pos hv_le_X
    have hc2 := count_eq_periodFiber_sum act M₀ (i := i) (j := k₂) h.mod_pos hv_le_X
    have hdiff := sum_periodic_diff_le (copPeriodFiber act M₀ i k₁) (copPeriodFiber act M₀ i k₂)
      M₀ v (var 0) h.mod_pos (hper k₁ hk₁) (hper k₂ hk₂) (hle1 k₁) hb
    ipra_derive [hc1, hc2, hdiff]
    unfold ReciprocalThreshold.excess
    have h1 := le_congr (congrMonus hc1.eqSymm hc2.eqSymm) (.eqRefl M₀) hdiff
    exact le_congr (pw_one _).eqSymm
      ((congrMul (pw_one M₀)
        ((Combinatorics.BinomialTheorem.congrPw (.eqRefl v) (pred_succ zero)).eqTrans (pw_zero v))).eqTrans
        (Common.mul_one_right M₀)).eqSymm h1
  exact ⟨hpair j zero hj h0r hbal, hpair zero j h0r hj hbal_sym⟩

/-- Explicit universal constant for the coprime-residue Mertens upper bound. -/
def coprimeMertensConst (M₀ r : PTm n) : PTm n :=
  coefficient one r (dyadicCost M₀ one + num 3 * one)

theorem coprimeMertensConst_ge_one {M₀ r : PTm n}
    (_hM₀ : Γ ⊢[PRAAx] le one M₀) (_hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le one (coprimeMertensConst M₀ r) := by
  unfold coprimeMertensConst coefficient
  have h1 : Γ ⊢[PRAAx] le one (pw two (one * r)) := pw_one_le Common.one_le_two _
  have h2 : Γ ⊢[PRAAx] le one (pw two r) := pw_one_le Common.one_le_two _
  have hz : Γ ⊢[PRAAx] le one (dyadicCost M₀ one + num 3 * one) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3 * one)) (le_add_left _ _)
  have h3 : Γ ⊢[PRAAx] le one (pw (r * (dyadicCost M₀ one + num 3 * one)) r) :=
    pw_one_le (Common.one_le_mul _ _ _hr hz) r
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two h1) h2)
      (by ipra_le!))
    h3

private theorem pw_two_le_sieveCutoff_cr {Δ : List (Fm PTm 1)} {r L Z : PTm 1} :
    Δ ⊢[PRAAx] le (pw two L) (sieveCutoff r one L one Z) := by
  unfold sieveCutoff
  refine pw_le_pw_exp Common.one_le_two ?_
  have hm : Δ ⊢[PRAAx] le L (num 12 * one * L) := by ipra_le!
  have hv : Δ ⊢[PRAAx] le one (DeterminantErrorSchedule.exponent (pw two (one * r))
      (GaussianCharacteristicSensitivity.sensitivity r (num 12 * one * L * Z)) one (num 12 * one * L)) := by
    unfold DeterminantErrorSchedule.exponent
    exact le_trans (by ipra_le! : Δ ⊢[PRAAx] le one (num 10)) (le_add_right _ _)
  exact le_trans hm (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hv))

/-- **General coprime-residue Mertens upper bound on `natEulerTable`**:
for any balanced `M₀`-periodic action of rank `r ≥ 1` compatible with selector `W`
on `copPrimeTable M₀`, and any `1 ≤ L` with `2 + N₀ ≤ 2^L`, the Euler product over
primes `p ≤ N₀ + 1` selected by `W` (and coprime to `M₀`) satisfies
`weight^r ≤ coprimeMertensConst M₀ r · L · denominator^r`. -/
theorem periodicCoprimeAction.weight_upper_on_natEulerTable {M : PRAModel} {x : M.V}
    {act : PTm 3} {W S : PTm 2} {M₀ r N₀ L z : PTm 1}
    (h : periodicCoprimeAction M x act W M₀ r)
    (hL : le one L ∈ theory M x)
    (hN : le (two + N₀) (pw two L) ∈ theory M x)
    (hsel_iff : ∀ j, lt j N₀ ∈ theory M x →
      (selected M x S j z ↔
        (isP (succ (succ j)) ≐ one) ∈ theory M x ∧
        (gcd (succ (succ j)) M₀ ≐ one) ∈ theory M x ∧
        selected M x W (FilteredEnumeration.rank copPrimePred j M₀) (var 0))) :
    le (pw (weight natEulerTable S N₀ z) r)
       (coprimeMertensConst M₀ r * L * pw (denominator natEulerTable N₀ z) r) ∈ theory M x := by
  have hM₀ := h.mod_pos
  have hr := h.rank_pos
  let Z := dyadicCost M₀ one + num 3 * one
  let X := sieveCutoff r one L one Z
  have hpow_le_X : le (pw two L) X ∈ theory M x := of_derivation .nil pw_two_le_sieveCutoff_cr
  have hX_pos : le one X ∈ theory M x := by
    ipra_derive [hpow_le_X]
    exact le_trans (pw_one_le Common.one_le_two L) hpow_le_X
  let N := copPrimeCount N₀ M₀
  let J := copPrimeCount (pred X) M₀
  have hcut : le N J ∈ theory M x := by
    ipra_derive [hN, hpow_le_X]
    have h2N_X : _ ⊢[PRAAx] le (two + N₀) X := le_trans hN hpow_le_X
    have hN₀_le_predX : [le (two + N₀) (pw two L), le (pw two L) X] ⊢[PRAAx] le N₀ (pred X) :=
      le_of_succ_le_succ_cr
        (le_trans (le_succ_self (succ N₀))
          (le_congr (EulerDomination.two_add N₀)
            (succ_pred_of_pos_cr (le_trans (pw_one_le Common.one_le_two L) hpow_le_X)).eqSymm h2N_X))
    exact rank_mono_cr copPrimePred hN₀_le_predX M₀
  have htable := h.copProductTable (X := X) (N := N) hX_pos
  have hwb := productTable.weight_bound_of_counts
    (g := copPrimeTable M₀) (W := W) (u := copSizeTable M₀)
    (A := copActionTable act M₀) (F := copMulTable M₀ X)
    (N := N) (J := J) (d := one) (L := L) (C := one) (H := M₀) (e := one)
    (K := copSizeCount X M₀) (k := zero)
    hcut (of_derivation .nil (le_refl one)) (of_derivation .nil (le_refl one))
    hL hr hM₀ (of_derivation .nil (le_refl one))
    htable
    (fun t ht => by
      rw [copPrimeTable_at]
      ipra_derive [hM₀, ht, hN]
      have hlt_N₀ : _ ⊢[PRAAx] lt (copPrimeVal t M₀) N₀ := lt_of_lt_copPrimeCount hM₀ ht
      have hle_2L : _ ⊢[PRAAx] le (succ (succ (copPrimeVal t M₀))) (pw two L) :=
        le_trans (le_congr (.eqRefl _) (EulerDomination.two_add N₀).eqSymm
          (by
            have : _ ⊢[PRAAx] le (succ (succ (copPrimeVal t M₀))) (succ N₀) :=
              Common.succ_le_succ hlt_N₀
            exact le_trans this (le_succ_self (succ N₀)))) hN
      exact .andI (copPrimeVal_spec hM₀).andE₁ hle_2L)
    (fun t ht => by
      rw [copPrimeTable_at]
      ipra_derive [hM₀, ht, hX_pos]
      have hlt_pX : _ ⊢[PRAAx] lt (copPrimeVal t M₀) (pred X) := lt_of_lt_copPrimeCount hM₀ ht
      exact le_congr (.eqRefl _) (succ_pred_of_pos_cr hX_pos) (Common.succ_le_succ hlt_pX))
    (fun b _ => copPrimeTable_count_le_one M₀ J b hM₀)
    (copSizeTable_sorted M₀ (one * X) hM₀)
    (fun l _ => by
      rw [copSizeTable_at]
      exact ⟨of_derivation .nil copSizeVal_pos, by
        ipra_derive [hM₀]
        exact lt_congr (.eqRefl l) (one_mul (copSizeVal l M₀)).eqSymm (le_copSizeVal hM₀)⟩)
    (h.copLabelCountBound (X := X))
  have hfit : ∀ t, lt t N ∈ theory M x → lt (inst2 (copPrimeTable M₀) t (var 0)) N₀ ∈ theory M x := by
    intro t ht; rw [copPrimeTable_at]; ipra_derive [hM₀, ht]; exact lt_of_lt_copPrimeCount hM₀ ht
  have hid := mapped_ratio_eq (A := WeightedSelection.factor natEulerTable S)
    (B := WeightedSelection.base natEulerTable) (g := copPrimeTable M₀)
    (F := WeightedSelection.factor (copPrimeTable M₀) W)
    (H := WeightedSelection.base (copPrimeTable M₀))
    (N := N₀) (J := N) (y := z) (z := var 0) (d := one) hfit
    (fun t ht => by
      have hgt := hfit t ht
      rw [copPrimeTable_at] at hgt
      simp only [WeightedSelection.factor, WeightedSelection.base, natEulerTable, inst2,
        PTm.subst_add, PTm.subst_succ, subst_eqb, Syn.subst_var, Matrix.cons_val_zero,
        ConciseIPRA.PTm.subst_zero]
      rw [show Syn.subst ![t, var 0] (copPrimeTable M₀) = copPrimeVal t M₀ from copPrimeTable_at M₀ t]
      have hrank : (FilteredEnumeration.rank copPrimePred (copPrimeVal t M₀) M₀ ≐ t) ∈ theory M x := by
        ipra_derive [hM₀]; exact copPrimeVal_rank hM₀
      have hiff := hsel_iff (copPrimeVal t M₀) hgt
      by_cases hw : selected M x W t (var 0)
      · have hs : selected M x S (copPrimeVal t M₀) z := hiff.mpr
          ⟨by ipra_derive [hM₀]; exact isP_of_prime (copPrimeVal_spec hM₀).andE₁,
           by ipra_derive [hM₀]; exact (copPrimeVal_spec hM₀).andE₂,
           by ipra_derive [hrank, hw]; exact (congrInst2 W hrank (.eqRefl (var 0))).eqTrans hw⟩
        ipra_derive [hw, hs]
        exact congrAdd (.eqRefl _) ((eqb_of_eq hw).eqTrans (eqb_of_eq hs).eqSymm)
      · have hns : ¬ selected M x S (copPrimeVal t M₀) z := fun hs => hw (by
          have hwt := (hiff.mp hs).2.2
          ipra_derive [hrank, hwt]
          exact (congrInst2 W hrank.eqSymm (.eqRefl (var 0))).eqTrans hwt)
        ipra_derive [nw := mem_neg_iff.mpr hw, ns := mem_neg_iff.mpr hns]
        exact congrAdd (.eqRefl _) ((eqb_of_ne nw).eqTrans (eqb_of_ne ns).eqSymm))
    (fun _ _ => by
      simp only [WeightedSelection.base, natEulerTable, inst2, PTm.subst_succ, Syn.subst_var,
        Matrix.cons_val_zero]
      exact of_derivation .nil (.eqRefl _))
    (fun j hj => by
      by_cases hs : selected M x S j z
      · have ⟨hisP, hcop, _⟩ := (hsel_iff j hj).mp hs
        let t₀ := FilteredEnumeration.rank copPrimePred j M₀
        have ht₀_hit : (inst2 (copPrimeTable M₀) t₀ (var 0) ≐ j) ∈ theory M x := by
          rw [copPrimeTable_at]
          ipra_derive [hM₀, hisP, hcop]
          exact copPrimeVal_of_coprime_prime_shift hM₀ (prime_of_isP hisP) hcop
        have ht₀_lt : lt t₀ N ∈ theory M x := by
          ipra_derive [hM₀, hisP, hcop, hj]
          exact lt_copPrimeCount_of_lt hM₀
            (lt_congr (copPrimeVal_of_coprime_prime_shift hM₀ (prime_of_isP hisP) hcop).eqSymm
              (.eqRefl N₀) hj)
        have hc1 := count_eq_one_of_inj_hit_cr ht₀_lt ht₀_hit (fun t _ hgt => by
          rw [copPrimeTable_at] at hgt ht₀_hit
          ipra_derive [hM₀, hgt, ht₀_hit]
          exact copPrimeVal_inj hM₀ (hgt.eqTrans ht₀_hit.eqSymm))
        ipra_derive [hc1]
        ipra_rw* [hc1] using [pw]
        exact mul_comm _ _
      · have hneut : (inst2 (WeightedSelection.factor natEulerTable S) j z ≐
            inst2 (WeightedSelection.base natEulerTable) j z) ∈ theory M x := by
          simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb,
            ConciseIPRA.PTm.subst_zero]
          ipra_derive [miss := mem_neg_iff.mpr hs]
          exact (congrAdd (.eqRefl _) (eqb_of_ne miss)).eqTrans (add_zero _)
        ipra_derive [hneut]
        ipra_rw* [hneut] using [pw])
  have hden_pos : le one (pw (denominator (copPrimeTable M₀) N (var 0)) r) ∈ theory M x := by
    have hd := WeightedSelection.positive (D := M) (x := x) (copPrimeTable M₀) N (var 0)
    ipra_derive [hd]; exact pw_one_le hd r
  ipra_derive [hwb, hid, hden_pos]
  have hid1 : _ ⊢[PRAAx]
      weight (copPrimeTable M₀) W N (var 0) * denominator natEulerTable N₀ z ≐
      denominator (copPrimeTable M₀) N (var 0) * weight natEulerTable S N₀ z :=
    (congrMul (.eqRefl _) (pw_one _).eqSymm).eqTrans
      (hid.eqTrans (congrMul (.eqRefl _) (pw_one _)))
  have hid_r : _ ⊢[PRAAx]
      pw (weight (copPrimeTable M₀) W N (var 0)) r * pw (denominator natEulerTable N₀ z) r ≐
      pw (denominator (copPrimeTable M₀) N (var 0)) r * pw (weight natEulerTable S N₀ z) r :=
    (pw_mul_bases _ _ r).eqSymm.eqTrans
      ((congrAp2 powF (.eqRefl r) hid1).eqTrans (pw_mul_bases _ _ r))
  exact Common.mul_cancel_le hden_pos (le_congr hid_r mertens_cancel_comm (mul_le_mul_right _ hwb))

-- ============================================================================
-- Section 3: Unconditional `p ≡ 1 (mod q)` Mertens upper bound in pure iPRA
-- ============================================================================

/-- Selector on `natEulerTable` selecting slot `i` iff `i + 2` is prime and `i + 2 ≡ 1 (mod q)`. -/
def modOnePrimeSelector : PTm 2 :=
  monus one (isP (succ (succ (var 0))) * eqb (rem (succ (succ (var 0))) (var 1)) (rem one (var 1)))

theorem modOnePrimeSelector_at (i q : PTm n) :
    inst2 modOnePrimeSelector i q =
      monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q)) := by
  unfold modOnePrimeSelector inst2
  rw [PTm.subst_monus, PTm.subst_mul, subst_isP]
  simp only [subst_eqb, rem, subst_ap2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem selected_modOnePrimeSelector_iff {M : PRAModel} {x : M.V} (i q : PTm 1) :
    selected M x modOnePrimeSelector i q ↔
      (isP (succ (succ i)) ≐ one) ∈ theory M x ∧
      (rem (succ (succ i)) q ≐ rem one q) ∈ theory M x := by
  unfold selected
  rw [modOnePrimeSelector_at]
  constructor
  · intro h
    have hprod : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ one) ∈ theory M x := by
      ipra_derive [h]
      refine .orE (isP_01 (succ (succ i))) ?_ ?_
      · have h0 : ((isP (succ (succ i)) ≐ zero) ::
            (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q)) ≐ zero) :: []) ⊢[PRAAx]
            monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q)) ≐ one :=
          (congrMonus (.eqRefl one) (mul_eq_zero_of_left Prf.hyp0)).eqTrans (monus_zero one)
        exact .botE _ (BoundedReflection.one_ne_zero _ (h0.eqSymm.eqTrans Prf.hyp1))
      · refine .orE (eq_or_ne (rem (succ (succ i)) q) (rem one q)) ?_ ?_
        · exact (congrMul Prf.hyp1 (eqb_of_eq Prf.hyp0)).eqTrans (one_mul one)
        · have h0 : (neg (rem (succ (succ i)) q ≐ rem one q) ::
              (isP (succ (succ i)) ≐ one) ::
              (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q)) ≐ zero) :: []) ⊢[PRAAx]
              monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q)) ≐ one :=
            (congrMonus (.eqRefl one) (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))).eqTrans (monus_zero one)
          exact .botE _ (BoundedReflection.one_ne_zero _ (h0.eqSymm.eqTrans Prf.hyp2))
    refine ⟨?_, ?_⟩
    · ipra_derive [hprod]
      refine .orE (isP_01 (succ (succ i))) ?_ Prf.hyp0
      exact .botE _ (BoundedReflection.one_ne_zero _ (hprod.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0)))
    · ipra_derive [hprod]
      refine Common.eq_of_eqb_ne (.impI ?_)
      exact BoundedReflection.one_ne_zero _ (hprod.wk.eqSymm.eqTrans (mul_eq_zero_of_right Prf.hyp0))
  · rintro ⟨hp, hr⟩
    ipra_derive [hp, hr]
    exact (congrMonus (.eqRefl one) ((congrMul hp (eqb_of_eq hr)).eqTrans (one_mul one))).eqTrans
      (monus_self one)

/-- Explicit universal constant for the `p ≡ 1 (mod q)` Mertens upper bound. -/
def modOneMertensConst (q : PTm n) : PTm n := coprimeMertensConst q (phi q)

theorem modOneMertensConst_ge_one {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (modOneMertensConst q) :=
  coprimeMertensConst_ge_one hq (AnalyticNumberTheory.Order.phi_positive hq)

private theorem reducedResidue_fiber_eq_one {M : PRAModel} {x : M.V} {q i j : PTm 1}
    (hq : le one q ∈ theory M x)
    (hi : lt i (phi q) ∈ theory M x)
    (hj : lt j (phi q) ∈ theory M x) :
    let act : PTm 3 := ReducedResidues.unitRank (Syn.subst ![var 2] q)
      (rem (var 0 * ReducedResidues.label (Syn.subst ![var 2] q) (var 1)) (Syn.subst ![var 2] q))
    (ap2 (sumF (copPeriodFiber act q i j)) q (var 0) ≐ one) ∈ theory M x := by
  intro act
  have hact_at (a : PTm 1) : inst3 act a j (var 0) =
      ReducedResidues.unitRank q (rem (a * ReducedResidues.label q j) q) := by
    simp only [act, inst3, ReducedResidues.subst_unitRank, rem, subst_ap2, PTm.subst_mul,
      ReducedResidues.subst_label, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      subst_lift3]
  have hq_pos : (q ≐ succ (pred q)) ∈ theory M x := by ipra_derive [hq]; exact Common.pos_of_one_le hq
  let lj := ReducedResidues.label q j
  let li := ReducedResidues.label q i
  have hlj_cop : (gcd q lj ≐ one) ∈ theory M x := by
    ipra_derive [hq, hj]; exact ReducedResidues.unit_label q j hq hj
  have hli_cop : (gcd q li ≐ one) ∈ theory M x := by
    ipra_derive [hq, hi]; exact ReducedResidues.unit_label q i hq hi
  have hli_lt : lt li q ∈ theory M x := by ipra_derive [hi]; exact ReducedResidues.below q i hi
  let invj := pw lj (pred (phi q))
  let astar := rem (li * invj) q
  have hlj_cop_sym : (gcd lj q ≐ one) ∈ theory M x := by
    ipra_derive [hq_pos, hlj_cop]; exact CoprimeModulus.cop_symm hq_pos hlj_cop
  have hinv_spec : (rem (invj * lj) q ≐ rem one q) ∈ theory M x := by
    ipra_derive [hq, hlj_cop_sym]; exact pow_pred_phi_mul_rem hq hlj_cop_sym
  have hastar_lt : lt astar q ∈ theory M x := by
    ipra_derive [hq_pos]; exact (div_mod_at (x := li * invj) hq_pos).andE₂
  have hastar_cop : (gcd astar q ≐ one) ∈ theory M x := by
    ipra_derive [hq_pos, hli_cop, hlj_cop_sym]
    have h1 := DiophantineNumberTheory.Coprime.coprime_mul_left
      (CoprimeModulus.cop_symm hq_pos hli_cop)
      (DiophantineNumberTheory.Coprime.coprime_pow_left hlj_cop_sym (pred (phi q)))
    exact (Gcd.gcd_rem (li * invj) q).eqTrans h1
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le one q)) with hq2 | hq1
  · have hastar_pos2 : le one astar ∈ theory M x := by
      ipra_derive [hq2, hastar_cop]
      exact .orE (zero_or_succ astar)
        (.botE _ ((Gcd.zero_not_coprime hq2.wk).impE
          ((Gcd.congrGcd Prf.hyp0.eqSymm (.eqRefl q)).eqTrans hastar_cop.wk)))
        (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _))
    let m₀ := pred astar
    have hm₀_lt : lt m₀ q ∈ theory M x := by
      ipra_derive [hastar_pos2, hastar_lt]
      exact le_congr (succ_pred_of_pos_cr hastar_pos2).eqSymm (.eqRefl q)
        (le_trans (le_succ_self astar) hastar_lt)
    have hm₀_succ : (succ m₀ ≐ astar) ∈ theory M x := by
      ipra_derive [hastar_pos2]; exact succ_pred_of_pos_cr hastar_pos2
    have hdel : Fm.all (lt (var 0) (Syn.shift q) ⟶
        (inst2 (copPeriodFiber act q i j) (var 0) (Syn.shift (var 0)) ≐
          inst2 (dB (succ (zero : PTm 2))) (var 0) (Syn.shift (pairT m₀ zero)))) ∈ theory M x := by
      refine (bounded_iff M x _ ?_ q).mpr ?_
      · exact trivial
      intro m hm
      simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      rw [copPeriodFiber_at, hact_at]
      by_cases heq : (m ≐ m₀) ∈ theory M x
      · have hsm : (succ m ≐ astar) ∈ theory M x := by
          ipra_derive [heq, hm₀_succ]; exact (congrSucc heq).eqTrans hm₀_succ
        have hrem_eq : (rem (succ m * lj) q ≐ li) ∈ theory M x := by
          ipra_derive [hq_pos, hsm, hinv_spec, hli_lt]
          have h1 := congrAp2 remF (congrMul hsm (.eqRefl lj)) (.eqRefl q)
          have h2 := Foundations.ChineseRemainder.rem_mul_right_congr lj hq_pos
            (Division.rem_idempotent (x := li * invj) hq_pos)
          have h3 : [q ≐ succ (pred q), succ m ≐ astar, rem (invj * lj) q ≐ rem one q, lt li q] ⊢[PRAAx]
              rem ((li * invj) * lj) q ≐ rem (li * (invj * lj)) q :=
            congrAp2 remF (mul_assoc li invj lj) (.eqRefl q)
          have h4 := Foundations.ChineseRemainder.rem_mul_congr_both hq_pos (.eqRefl (rem li q)) hinv_spec
          have h5 : _ ⊢[PRAAx] rem (li * one) q ≐ li :=
            (congrAp2 remF (Common.mul_one_right li) (.eqRefl q)).eqTrans
              (Division.div_mod_of_lt hq_pos hli_lt).andE₂
          exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))
        ipra_derive [heq, hsm, hastar_cop, hrem_eq, hq, hi]
        have hrank_i : _ ⊢[PRAAx] ReducedResidues.unitRank q (rem (succ m * lj) q) ≐ i :=
          (rank_congr_cr Totient.totBody hrem_eq (.eqRefl q)).eqTrans
            (ReducedResidues.rank_label q i hq hi)
        have hcop_m : _ ⊢[PRAAx] gcd (succ m) q ≐ one :=
          (Gcd.congrGcd hsm (.eqRefl q)).eqTrans hastar_cop
        have h1 := (congrMul (eqb_of_eq hcop_m) (eqb_of_eq hrank_i)).eqTrans (one_mul one)
        have h2 := (delta_at (succ (zero : PTm 2)) m₀ m zero).eqTrans
          ((congrMul (eqb_of_eq heq.eqSymm) (by
            simp only [inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; exact .eqRefl one)).eqTrans (one_mul one))
        exact h1.eqTrans h2.eqSymm
      · have hne_d : neg (m₀ ≐ m) ∈ theory M x :=
          mem_neg_iff.mpr fun h => heq (by ipra_derive [h]; exact h.eqSymm)
        by_cases hcop_m : (gcd (succ m) q ≐ one) ∈ theory M x
        · have hne_r : neg (ReducedResidues.unitRank q (rem (succ m * lj) q) ≐ i) ∈ theory M x := by
            refine mem_neg_iff.mpr fun hri => heq ?_
            ipra_derive [hcop_m, hri, hq, hq2, hq_pos, hm, hli_lt, hlj_cop_sym, hinv_spec, hm₀_succ, hastar_lt]
            have hinv_r : _ ⊢[PRAAx] rem (lj * invj) q ≐ rem one q :=
              (congrAp2 remF (mul_comm lj invj) (.eqRefl q)).eqTrans hinv_spec
            have hprod_cop := ModularArithmetic.unit_image q lj invj (succ m) hq hinv_r
              (Gcd.coprime_symm hcop_m)
            have hprod_cop' : _ ⊢[PRAAx] gcd q (rem (succ m * lj) q) ≐ one :=
              (Gcd.congrGcd (.eqRefl q) (congrAp2 remF (mul_comm (succ m) lj) (.eqRefl q))).eqTrans hprod_cop
            have hlab := (ReducedResidues.unit_rank q (rem (succ m * lj) q) hq
              (div_mod_at (x := succ m * lj) hq_pos).andE₂ hprod_cop').andE₂
            have hrem_li : _ ⊢[PRAAx] rem (succ m * lj) q ≐ li :=
              hlab.eqSymm.eqTrans (Foundations.SequenceComposition.entry_congr (.eqRefl _) hri)
            have hundo := ModularArithmetic.undo_unit_mod q lj invj (succ m) hq hinv_r
            have hsm_rem : _ ⊢[PRAAx] rem (succ m) q ≐ astar :=
              hundo.eqSymm.eqTrans ((congrAp2 remF (congrMul (.eqRefl invj)
                ((congrAp2 remF (mul_comm lj (succ m)) (.eqRefl q)).eqTrans hrem_li)) (.eqRefl q)).eqTrans
                (congrAp2 remF (mul_comm invj li) (.eqRefl q)))
            have hsm_eq : _ ⊢[PRAAx] succ m ≐ astar :=
              .orE (lt_or_eq_of_le hm)
                ((Division.div_mod_of_lt hq_pos.wk Prf.hyp0).andE₂.eqSymm.eqTrans hsm_rem.wk)
                (.botE _ ((Gcd.zero_not_coprime hq2.wk).impE
                  ((Gcd.congrGcd (rem_self_cr q).eqSymm (.eqRefl q)).eqTrans
                    ((Gcd.gcd_rem q q).eqTrans
                      ((Gcd.congrGcd Prf.hyp0.eqSymm (.eqRefl q)).eqTrans hcop_m.wk)))))
            exact succ_inj (hsm_eq.eqTrans hm₀_succ.eqSymm)
          ipra_derive [hne_r, hne_d]
          exact ((congrMul (.eqRefl _) (eqb_of_ne hne_r)).eqTrans (mul_zero _)).eqTrans
            (((delta_at (succ (zero : PTm 2)) m₀ m zero).eqTrans
              ((congrMul (eqb_of_ne hne_d) (.eqRefl _)).eqTrans (zero_mul _)))).eqSymm
        · have hncop_m := mem_neg_iff.mpr hcop_m
          ipra_derive [hncop_m, hne_d]
          exact ((congrMul (eqb_of_ne hncop_m) (.eqRefl _)).eqTrans (zero_mul _)).eqTrans
            (((delta_at (succ (zero : PTm 2)) m₀ m zero).eqTrans
              ((congrMul (eqb_of_ne hne_d) (.eqRefl _)).eqTrans (zero_mul _)))).eqSymm
    ipra_derive [hdel, hm₀_lt]
    exact (sum_congr_bounded _ _ _ _ _ hdel).eqTrans
      ((sum_delta (succ (zero : PTm 2)) (x := zero) hm₀_lt).eqTrans (by
        simp only [inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; exact .eqRefl one))
  · ipra_derive [hq, hq1, hi]
    have hq_eq1 : _ ⊢[PRAAx] q ≐ one := le_antisymm hq1 hq
    have hphi1 : _ ⊢[PRAAx] phi q ≐ one :=
      (congrAp2 (sumF Totient.totBody) hq_eq1 hq_eq1).eqTrans
        ((sum_succ' Totient.totBody zero one).eqTrans
          ((congrAdd (sum_zero _ _) (by
            rw [Totient.inst2_tot]
            exact eqb_of_eq ((Gcd.gcd_comm zero one).eqTrans (Gcd.gcd_zero_right one)))).eqTrans
            (zero_add one)))
    have hi0 : _ ⊢[PRAAx] i ≐ zero := Order.eq_zero_of_lt_one (lt_congr (.eqRefl i) hphi1 hi)
    have hsum1 := (congrAp2 (sumF (copPeriodFiber act q i j)) hq_eq1 (.eqRefl (var 0))).eqTrans
      ((sum_succ' (copPeriodFiber act q i j) zero (var 0)).eqTrans
        ((congrAdd (sum_zero _ _) (.eqRefl _)).eqTrans (zero_add _)))
    rw [copPeriodFiber_at, hact_at] at hsum1
    have hc1 : _ ⊢[PRAAx] gcd (succ zero) q ≐ one :=
      (Gcd.congrGcd (.eqRefl one) hq_eq1).eqTrans (Gcd.gcd_of_dvd (dvd_refl one))
    have hrem0 : _ ⊢[PRAAx] rem (succ zero * ReducedResidues.label q j) q ≐ zero :=
      (congrAp2 remF (.eqRefl _) hq_eq1).eqTrans (rem_mod_one _)
    have hr0 : _ ⊢[PRAAx] ReducedResidues.unitRank q (rem (succ zero * ReducedResidues.label q j) q) ≐ i :=
      (rank_congr_cr Totient.totBody hrem0 (.eqRefl q)).eqTrans
        ((rank_zero_cr Totient.totBody q).eqTrans hi0.eqSymm)
    exact hsum1.eqTrans ((congrMul (eqb_of_eq hc1) (eqb_of_eq hr0)).eqTrans (one_mul one))

/-- Model-point `up_H` Mertens upper bound for primes `p ≡ 1 (mod q)` at `m = phi q`. -/
theorem modOnePrime_weight_upper_in_model {M : PRAModel} {x : M.V} {N₀ L q : PTm 1}
    (hq : le one q ∈ theory M x)
    (hL : le one L ∈ theory M x)
    (hN : le (two + N₀) (pw two L) ∈ theory M x) :
    le (pw (weight natEulerTable modOnePrimeSelector N₀ q) (phi q))
       (modOneMertensConst q * L * pw (denominator natEulerTable N₀ q) (phi q)) ∈ theory M x := by
  let act : PTm 3 := ReducedResidues.unitRank (Syn.subst ![var 2] q)
    (rem (var 0 * ReducedResidues.label (Syn.subst ![var 2] q) (var 1)) (Syn.subst ![var 2] q))
  let W : PTm 2 := monus one
    (eqb (rem (succ (succ (copPrimeVal (var 0) (Syn.subst ![var 1] q)))) (Syn.subst ![var 1] q))
         (rem one (Syn.subst ![var 1] q)))
  have hact_at (a j : PTm 1) : inst3 act a j (var 0) =
      ReducedResidues.unitRank q (rem (a * ReducedResidues.label q j) q) := by
    simp only [act, inst3, ReducedResidues.subst_unitRank, rem, subst_ap2, PTm.subst_mul,
      ReducedResidues.subst_label, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      subst_lift3]
  have hact_at2 (a b : PTm 2) : inst3 act a b (var 1) =
      ReducedResidues.unitRank (Syn.shift q)
        (rem (a * ReducedResidues.label (Syn.shift q) b) (Syn.shift q)) := by
    simp only [act, inst3, ReducedResidues.subst_unitRank, rem, subst_ap2, PTm.subst_mul,
      ReducedResidues.subst_label, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      subst_lift3_var1]
  have hW_at (t : PTm 1) : inst2 W t (var 0) =
      monus one (eqb (rem (succ (succ (copPrimeVal t q))) q) (rem one q)) := by
    simp only [W, copPrimeVal, inst2, PTm.subst_monus, subst_eqb, rem, subst_ap2,
      PTm.subst_succ, PTm.subst_pred, PTm.subst_add, subst_sel_cr,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, subst_lift2]
  have hq_pos : (q ≐ succ (pred q)) ∈ theory M x := by ipra_derive [hq]; exact Common.pos_of_one_le hq
  have haction : periodicCoprimeAction M x act W q (phi q) := by
    refine ⟨hq, by ipra_derive [hq]; exact AnalyticNumberTheory.Order.phi_positive hq,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a j ha hj
      rw [hact_at]
      ipra_derive [hq, hq_pos, ha, hj]
      have hlj := ReducedResidues.unit_label q j hq hj
      have hcop := DiophantineNumberTheory.Coprime.coprime_mul_left ha (CoprimeModulus.cop_symm hq_pos hlj)
      have hrem_cop : _ ⊢[PRAAx] gcd q (rem (a * ReducedResidues.label q j) q) ≐ one :=
        Gcd.coprime_symm ((Gcd.gcd_rem (a * ReducedResidues.label q j) q).eqTrans hcop)
      exact (ReducedResidues.unit_rank q (rem (a * ReducedResidues.label q j) q) hq
        (div_mod_at (x := a * ReducedResidues.label q j) hq_pos).andE₂ hrem_cop).andE₁
    · intro j hj
      rw [hact_at]
      ipra_derive [hq, hq_pos, hj]
      have hrem : _ ⊢[PRAAx] rem (one * ReducedResidues.label q j) q ≐ ReducedResidues.label q j :=
        (congrAp2 remF (one_mul _) (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos (ReducedResidues.below q j hj)).andE₂
      exact (rank_congr_cr Totient.totBody hrem (.eqRefl q)).eqTrans
        (ReducedResidues.rank_label q j hq hj)
    · intro j _
      rw [hact_at2, hact_at2]
      exact of_derivation (M := M) (x := x) .nil
        (.allI (rank_congr_cr Totient.totBody
          ((congrAp2 remF (add_mul _ _ _) (.eqRefl _)).eqTrans
            (rem_add_of_dvd _ (dvd_of_multiple (.eqRefl _))))
          (.eqRefl (Syn.shift q))))
    · intro a b j ha hb hj
      rw [hact_at, hact_at, hact_at]
      ipra_derive [hq, hq_pos, ha, hb, hj]
      have hlj := ReducedResidues.unit_label q j hq hj
      have hb_cop := DiophantineNumberTheory.Coprime.coprime_mul_left hb (CoprimeModulus.cop_symm hq_pos hlj)
      have hb_rem_cop : _ ⊢[PRAAx] gcd q (rem (b * ReducedResidues.label q j) q) ≐ one :=
        Gcd.coprime_symm ((Gcd.gcd_rem (b * ReducedResidues.label q j) q).eqTrans hb_cop)
      have hlab := (ReducedResidues.unit_rank q (rem (b * ReducedResidues.label q j) q) hq
        (div_mod_at (x := b * ReducedResidues.label q j) hq_pos).andE₂ hb_rem_cop).andE₂
      have hrem1 := congrAp2 remF (congrMul (.eqRefl a) hlab) (.eqRefl q)
      have hrem2 := Foundations.ChineseRemainder.rem_mul_congr_both hq_pos (.eqRefl (rem a q))
        (Division.rem_idempotent (x := b * ReducedResidues.label q j) hq_pos)
      exact rank_congr_cr Totient.totBody
        (hrem1.eqTrans (hrem2.eqTrans
          (congrAp2 remF (mul_assoc a b (ReducedResidues.label q j)).eqSymm (.eqRefl q)))).eqSymm
        (.eqRefl q)
    · intro t j hj hsel
      unfold selected at hsel
      rw [hW_at] at hsel
      rw [hact_at]
      ipra_derive [hq, hq_pos, hj, hsel]
      have hrem := (Foundations.ChineseRemainder.rem_mul_right_congr (ReducedResidues.label q j) hq_pos
        (Common.eq_of_eqb_ne (.impI (BoundedReflection.one_ne_zero _
          (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans hsel.wk))))).eqTrans
        ((congrAp2 remF (one_mul _) (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos (ReducedResidues.below q j hj)).andE₂)
      exact (rank_congr_cr Totient.totBody hrem (.eqRefl q)).eqTrans
        (ReducedResidues.rank_label q j hq hj)
    · intro i j hi hj
      have h1 := reducedResidue_fiber_eq_one hq hi hj
      have h2 := reducedResidue_fiber_eq_one hq hi (by ipra_derive [hq]; exact AnalyticNumberTheory.Order.phi_positive hq)
      ipra_derive [h1, h2]
      exact h1.eqTrans h2.eqSymm
  exact haction.weight_upper_on_natEulerTable hL hN (fun j _ => by
    rw [selected_modOnePrimeSelector_iff]
    unfold selected
    rw [hW_at]
    constructor
    · rintro ⟨hisP, hrem⟩
      have hcop : (gcd (succ (succ j)) q ≐ one) ∈ theory M x := by
        ipra_derive [hq_pos, hrem]
        exact (Gcd.gcd_rem (succ (succ j)) q).eqSymm.eqTrans
          ((Gcd.congrGcd hrem (.eqRefl q)).eqTrans
            ((Gcd.gcd_rem one q).eqTrans
              (Gcd.coprime_of_one_add_mul (M := q) (u := zero)
                ((congrAdd (.eqRefl one) (mul_zero q)).eqTrans (add_zero one)).eqSymm)))
      refine ⟨hisP, hcop, ?_⟩
      ipra_derive [hq, hisP, hcop, hrem]
      have hval := copPrimeVal_of_coprime_prime_shift hq (prime_of_isP hisP) hcop
      have hrem' := (congrAp2 remF (congrSucc (congrSucc hval)) (.eqRefl q)).eqTrans hrem
      exact (congrMonus (.eqRefl one) (eqb_of_eq hrem')).eqTrans (monus_self one)
    · rintro ⟨hisP, hcop, hwt⟩
      refine ⟨hisP, ?_⟩
      ipra_derive [hq, hisP, hcop, hwt]
      have hval := copPrimeVal_of_coprime_prime_shift hq (prime_of_isP hisP) hcop
      exact (congrAp2 remF (congrSucc (congrSucc hval)).eqSymm (.eqRefl q)).eqTrans
        (Common.eq_of_eqb_ne (.impI (BoundedReflection.one_ne_zero _
          (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans hwt.wk)))))

private def modOneMertensQF : Fm PTm 1 :=
  le one (sndT (var 0)) ⟶
    le one (sndT (fstT (var 0))) ⟶
    le (two + fstT (fstT (var 0))) (pw two (sndT (fstT (var 0)))) ⟶
    le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector))
              (fstT (fstT (var 0))) (sndT (var 0))) (phi (sndT (var 0))))
       (modOneMertensConst (sndT (var 0)) * sndT (fstT (var 0)) *
          pw (ap2 (prodF (WeightedSelection.base natEulerTable))
                (fstT (fstT (var 0))) (sndT (var 0))) (phi (sndT (var 0))))

private theorem modOneMertens_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all modOneMertensQF := by
  refine pra_of_models (.all (.qf ⟨trivial, trivial, trivial, trivial⟩)) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  change modOneMertensQF ∈ theory M x
  unfold modOneMertensQF
  rw [mem_imp_iff, mem_imp_iff, mem_imp_iff]
  intro hq hL hN
  exact modOnePrime_weight_upper_in_model hq hL hN

private theorem modOneMertens_open : ([] : List (Fm PTm 1)) ⊢[PRAAx] modOneMertensQF :=
  modOneMertens_closed.allOpen

/-- **Unconditional `p ≡ 1 (mod q)` Mertens upper bound in pure embedded iPRA**:
for `1 ≤ q`, `1 ≤ L`, and `2 + N₀ ≤ 2^L`,
`weight(N₀, q)^{φ(q)} ≤ modOneMertensConst q · L · denominator(N₀, q)^{φ(q)}`. -/
theorem modOnePrime_weight_mertens_upper {N₀ L q : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hN : Γ ⊢[PRAAx] le (two + N₀) (pw two L)) :
    Γ ⊢[PRAAx]
      le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N₀ q) (phi q))
         (modOneMertensConst q * L *
            pw (ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ q) (phi q)) := by
  have h0 : Γ ⊢[PRAAx] modOneMertensQF.subst ![pairT (pairT N₀ L) q] :=
    inst (Γ := Γ) modOneMertens_open ![pairT (pairT N₀ L) q]
  unfold modOneMertensQF at h0
  have hsubst_pw : ∀ (b u : PTm 1),
      Syn.subst ![pairT (pairT N₀ L) q] (pw b u) =
        pw (Syn.subst ![pairT (pairT N₀ L) q] b) (Syn.subst ![pairT (pairT N₀ L) q] u) := by
    intro b u; simp [pw]
  have hsubst_c : ∀ u : PTm 1,
      Syn.subst ![pairT (pairT N₀ L) q] (modOneMertensConst u) =
        modOneMertensConst (Syn.subst ![pairT (pairT N₀ L) q] u) := by
    intro u
    simp [modOneMertensConst, coprimeMertensConst, coefficient, dyadicCost, pw, two]
  simp only [Fm.subst_imp, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, hsubst_c, hsubst_pw,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h0
  have hfst1 : Γ ⊢[PRAAx] fstT (pairT (pairT N₀ L) q) ≐ pairT N₀ L := fst_pair _ _
  have hq_eq : Γ ⊢[PRAAx] sndT (pairT (pairT N₀ L) q) ≐ q := snd_pair _ _
  have hN₀ : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT N₀ L) q)) ≐ N₀ :=
    (congrFst hfst1).eqTrans (fst_pair N₀ L)
  have hL_eq : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT N₀ L) q)) ≐ L :=
    (congrSnd hfst1).eqTrans (snd_pair N₀ L)
  have hq' : Γ ⊢[PRAAx] le one (sndT (pairT (pairT N₀ L) q)) :=
    le_congr (.eqRefl one) hq_eq.eqSymm hq
  have hL' : Γ ⊢[PRAAx] le one (sndT (fstT (pairT (pairT N₀ L) q))) :=
    le_congr (.eqRefl one) hL_eq.eqSymm hL
  have hN' : Γ ⊢[PRAAx] le (two + fstT (fstT (pairT (pairT N₀ L) q)))
      (pw two (sndT (fstT (pairT (pairT N₀ L) q)))) :=
    le_congr (congrAdd (.eqRefl two) hN₀.eqSymm)
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hL_eq.eqSymm) hN
  have hres := Prf.impE (Prf.impE (Prf.impE h0 hq') hL') hN'
  have hphi_eq : Γ ⊢[PRAAx] phi (sndT (pairT (pairT N₀ L) q)) ≐ phi q :=
    congrAp2 (sumF Totient.totBody) hq_eq hq_eq
  have hmc_eq : Γ ⊢[PRAAx] modOneMertensConst (sndT (pairT (pairT N₀ L) q)) ≐ modOneMertensConst q := by
    unfold modOneMertensConst coprimeMertensConst coefficient dyadicCost
    exact congrMul (congrMul (congrMul (congrMul (.eqRefl two)
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrMul (.eqRefl one) hphi_eq)))
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hphi_eq)) (.eqRefl _))
      (Combinatorics.BinomialTheorem.congrPw
        (congrMul hphi_eq (congrAdd (congrAdd (congrMul hq_eq hq_eq)
          (congrMul (.eqRefl two) (congrMul (.eqRefl one) hq_eq))) (.eqRefl _)))
        hphi_eq)
  exact le_congr
    (Combinatorics.BinomialTheorem.congrPw
      (congrAp2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) hN₀ hq_eq) hphi_eq)
    (congrMul (congrMul hmc_eq hL_eq)
      (Combinatorics.BinomialTheorem.congrPw
        (congrAp2 (prodF (WeightedSelection.base natEulerTable)) hN₀ hq_eq) hphi_eq))
    hres

/-- Unconditional model-point `up_H` bound for `p ≡ 1 (mod q)` along `dyadicEulerSchedule`. -/
theorem modOnePrime_dyadicSchedule_up_H {D : PRAModel} {x : D.V} {E₀ k q : PTm 1}
    (hq : le one q ∈ theory D x) (hE₀ : le two E₀ ∈ theory D x) :
    le (pw (weight natEulerTable modOnePrimeSelector (inst2 dyadicEulerSchedule k E₀) q) (phi q))
       (modOneMertensConst q * (E₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) q) (phi q))
       ∈ theory D x := by
  ipra_derive [hq, hE₀]
  have hL : _ ⊢[PRAAx] le one (E₀ + k) :=
    le_trans (le_succ_self one) (le_trans hE₀ (le_add_right E₀ k))
  exact modOnePrime_weight_mertens_upper hq hL
    (le_congr (.eqRefl _) (two_add_dyadicEulerSchedule hE₀) (le_refl _))

/-- Unconditional model-point `up_H` bound for `p ≡ 1 (mod q)` along `geomEulerSchedule`. -/
theorem modOnePrime_geomSchedule_up_H {D : PRAModel} {x : D.V} {E₀ R k q : PTm 1}
    (hq : le one q ∈ theory D x) (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x) :
    le (pw (weight natEulerTable modOnePrimeSelector (inst2 geomEulerSchedule k (pairT E₀ R)) q) (phi q))
       (modOneMertensConst q * (E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) q) (phi q))
       ∈ theory D x := by
  ipra_derive [hq, hE₀, hR]
  have hL : _ ⊢[PRAAx] le one (E₀ * pw R k) :=
    Common.one_le_mul _ _ (le_trans (le_succ_self one) hE₀)
      (pw_one_le (le_trans (le_succ_self one) hR) k)
  exact modOnePrime_weight_mertens_upper hq hL
    (le_congr (.eqRefl _) (two_add_geomEulerSchedule hE₀ hR) (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
