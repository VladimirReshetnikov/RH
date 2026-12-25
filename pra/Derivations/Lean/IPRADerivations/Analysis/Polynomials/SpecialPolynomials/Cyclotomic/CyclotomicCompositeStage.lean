import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCompositeDivides

/-!
# The fold over the divisors: exactness at `m` from exactness below `m` and one coprimality step

Notation: `m = k+1`, `T = table k`, and `S_j = stage k j = divisorStage T m j`, the product of the
computed lists `Φ_e` over `1 ≤ e < j`, `e ∣ m` (so `S_m = P_m`, the divisor product of the
cyclotomic program, and `S_0 = S_1 = 1`). `dividesBinomial`, `phiDivides`, `productOf` are as in
`CyclotomicCompositeDivides`; `cyclotomicExact k` says that every division at `m' ≤ k` is exact.

The one input that is not proved here is the coprimality step `stageCoprime k d`: for
`2 ≤ d < m` with `d ∣ m`, if all divisions below `m` are exact and `S_d ∣ X^m − 1`, then
`Φ_d ∣ (X^m − 1)/S_d` (the computed cofactor). Classically this holds because `Φ_d` divides
`X^d − 1 ∣ X^m − 1` and is coprime to every `Φ_e` with `e ≠ d`, hence to `S_d`.
`coprimeStages` is its universal closure `∀k ∀d`.

Proved, for arbitrary terms:

* `stage_law`: the fold invariant: for `j ≤ m`, the leading coefficient of `S_j` is one, and for
  `j ≥ 2`, `S_j ∣ X^m − 1` (bounded quantifier-free induction on `j`). The step at a divisor
  `d = 1` uses `Φ_1 = X − 1` and the geometric factorization; the step at a divisor `d ≥ 2` uses
  `stageCoprime k d` and `CyclotomicCompositeDivides.next_divides`; the leading coefficient of `Φ_d`
  is one by exactness at `d` (`CyclotomicCompositeValues.phi_lead`);
* `exact_step`: **from `cyclotomicExact k` and `coprimeStages`, `exactAt k`**, i.e. `P_m ∣ X^m − 1`
  (for `m = 1` the divisor product is constant).

Hypotheses that remain: `coprimeStages` (used only through `stageCoprime k d` at divisors
`2 ≤ d < m` of `m`).
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeStage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open RationalGaussianEmbedding (embed)
open RationalPolynomialProductGaussianEmbedding (product)
open CyclotomicProgramDivisorProduct (divisorStage stage_zero stage_succ)
open CyclotomicProgramTable (table cyclotomicList table_entry table_good)
open CyclotomicExactDivides (exactAt cyclotomicExact divisorDegree exact_at_of)
open CyclotomicCompositeValues (degreeOf monicOf productOf product_lead phi_lead phi_degree_positive
  phi_positive)
open CyclotomicCompositeDivides (dividesBinomial phiDivides lead_congr divides_congr next_divides
  first_divides divisor_degree_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Definitions -/

/-- `S_j`: the product of the computed `Φ_e` over the divisors `1 ≤ e < j` of `m = k+1`. -/
def stage (k j : PTm n) : PTm n := divisorStage (table k) (succ k) j

/-- **The coprimality step at a divisor `d` of `m = k+1`**: if every division below `m` is exact
and `S_d ∣ X^m − 1`, then `Φ_d ∣ (X^m − 1)/S_d`. -/
def stageCoprime (k d : PTm n) : Fm PTm n :=
  cyclotomicExact k ⟶ le two d ⟶ lt d (succ k) ⟶ (rem (succ k) d ≐ zero) ⟶
    dividesBinomial (stage k d) k ⟶ phiDivides (stage k d) (cyclotomicList d) k

/-- The coprimality step at every `k` and every `d`. -/
def coprimeStages : Fm PTm n := .all (.all (stageCoprime (var 1) (var 0)))

/-- The fold invariant at step `j`. -/
def stageLaw (k j : PTm n) : Fm PTm n :=
  le j (succ k) ⟶ (embed (entry (stage k j) zero) ≐ qone) ⋏ (le two j ⟶ dividesBinomial (stage k j) k)

ipra_subst stage
ipra_subst stageCoprime
ipra_subst coprimeStages
ipra_subst stageLaw

theorem coprime_at (k d : PTm n) (h : Γ ⊢[PRAAx] coprimeStages) : Γ ⊢[PRAAx] stageCoprime k d := by
  have h1 : Γ ⊢[PRAAx] .all (stageCoprime (Syn.shift k) (var 0)) := by
    simpa only [coprimeStages, Fm.subst_all, subst_stageCoprime, Syn.subst_var, Syn.up_one, Syn.up_zero,
      Syn.inst_zero] using h.allE k
  simpa only [subst_stageCoprime, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h1.allE d

theorem stage_positive (k j : PTm n) (hj : Γ ⊢[PRAAx] le j (succ k)) :
    Γ ⊢[PRAAx] length (stage k j) ≐ succ (pred (length (stage k j))) :=
  Common.pos_of_one_le (CyclotomicProgramDivisorProduct.stage_good (table k) (succ k) j (table_good k) hj).andE₁

/-! ### The fold -/

theorem stage_base (k : PTm n) : Γ ⊢[PRAAx] stageLaw k zero := by
  refine .impI (.andI ?_ (.impI ?_))
  · exact (RationalGaussianEmbedding.embed_congr ((entry_congr (stage_zero _ _) (.eqRefl _)).eqTrans
      (singleton_lookup _))).eqTrans RationalGaussianEmbedding.embed_one
  · exact lt_zero_absurd (i := one) _ Prf.hyp0

private theorem cyclotomic_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] cyclotomicList a ≐ cyclotomicList b := by
  ipra_congr (cyclotomicList (var 0) : PTm 1) with [h]

private theorem stage_congr (k : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] stage k a ≐ stage k b := by
  ipra_congr (stage (var 0) (var 1) : PTm 2) with [.eqRefl k, h]

private theorem product_stage_congr (k j : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] product (stage k j) a (pred (length (stage k j))) (pred (length a)) ≐
      product (stage k j) b (pred (length (stage k j))) (pred (length b)) := by
  ipra_congr (product (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl _, h, .eqRefl _, (congrPred (congrFst h) : Γ ⊢[PRAAx] pred (length a) ≐ pred (length b))]

theorem stage_step (k j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hCop : Γ ⊢[PRAAx] coprimeStages) (ih : Γ ⊢[PRAAx] stageLaw k j) :
    Γ ⊢[PRAAx] stageLaw k (succ j) := by
  unfold stageLaw
  ipra_enter [hlt] with [hExact, hCop, ih]
  have below := le_trans (le_succ_self j) hlt
  have prev := ih.impE below
  have leadS := prev.andE₁
  have later := prev.andE₂
  have hjk : _ ⊢[PRAAx] le j k := (succ_monus_succ _ _).eqSymm.eqTrans hlt
  ipra_cases zero_or_succ j as [hj0, hjs] with [hExact, hCop, hlt, below, leadS, later, hjk]
  · -- `j = 0`: the index zero is skipped
    have keep : _ ⊢[PRAAx] stage k (succ j) ≐ stage k j :=
      (stage_succ _ _ _).eqTrans (RationalArithmetic.select_zero _ _ _ ((Common.congrSg hj0).eqTrans Signum.sg_zero))
    refine .andI (lead_congr keep.eqSymm leadS) ?_
    ipra_enter [h2] with [hj0]
    exact lt_irrefl _ _ (le_congr (.eqRefl _) (congrSucc hj0) h2)
  · have hj1 := Common.one_le_of_pos hjs
    ipra_cases zero_or_succ (rem (succ k) j) as [hrem, hrem_pos] with [hExact, hCop, hlt, below, leadS, later, hjk, hjs, hj1]
    · -- `j ∣ m`: multiply by `Φ_j`
      have hT := table_entry k j hjk
      have hstep := (stage_succ _ _ _).eqTrans ((RationalArithmetic.select_one _ _ _
        ((Common.congrSg hjs).eqTrans (Signum.sg_succ _))).eqTrans
          ((RationalArithmetic.select_zero _ _ _ ((Common.congrSg hrem).eqTrans Signum.sg_zero)).eqTrans
            (product_stage_congr k j hT)))
      have exactPrev := exact_at_of k (pred j) hExact (le_congr hjs (.eqRefl _) hjk)
      have leadP := lead_congr (cyclotomic_congr hjs.eqSymm) (phi_lead (pred j) exactPrev)
      have hS := stage_positive k j below
      have he := phi_degree_positive j hj1
      refine .andI (lead_congr hstep.eqSymm (product_lead _ _ leadS leadP)) ?_
      ipra_enter [_h2] with [hstep, hExact, hCop, hlt, leadS, later, hjs, hrem, hS, he, leadP]
      refine divides_congr hstep.eqSymm ?_
      ipra_cases zero_or_succ (pred j) as [hp0, hps] with [hExact, hCop, hlt, leadS, later, hjs, hrem, hS, he, leadP]
      · -- `j = 1`: `Φ_1 = X − 1`
        have j1 := hjs.eqTrans (congrSucc hp0)
        exact first_divides _ _ k
          ((congrFst (stage_congr k j1)).eqTrans
            ((congrFst (CyclotomicCompositeDivides.stage_one (table k) (succ k))).eqTrans (singleton_length _)))
          leadS (phi_positive j) leadP (cyclotomic_congr j1) he
      · -- `j ≥ 2`: the coprimality step
        have two_j := le_congr (.eqRefl _) (hjs.eqTrans (congrSucc hps)).eqSymm
          (Common.succ_le_succ (Common.succ_le_succ (zero_le _)))
        have hDS := later.impE two_j
        have hR := (((((coprime_at k j hCop).impE hExact).impE two_j).impE hlt).impE hrem).impE hDS
        exact next_divides _ _ k hS (phi_positive j) leadS leadP hDS he hR
    · -- `j ∤ m`: the stage does not move
      have keep : _ ⊢[PRAAx] stage k (succ j) ≐ stage k j :=
        (stage_succ _ _ _).eqTrans (CyclotomicCompositeDivides.step_keep _ _ _ _
          ((Common.congrSg hjs).eqTrans (Signum.sg_succ _)) ((Common.congrSg hrem_pos).eqTrans (Signum.sg_succ _)))
      refine .andI (lead_congr keep.eqSymm leadS) ?_
      ipra_enter [_h2] with [keep, later, hjs, hrem_pos]
      refine divides_congr keep.eqSymm (.impE later ?_)
      ipra_cases zero_or_succ (pred j) as [hp0, hps] with [hjs, hrem_pos]
      · -- `j = 1` divides every `m`
        have r0 := (congrAp2 remF (.eqRefl (succ k)) (hjs.eqTrans (congrSucc hp0))).eqTrans
          (CyclotomicCompositeDivides.rem_one (succ k))
        exact lt_zero_absurd (i := pred (rem (succ k) j)) _ ((monus_zero _).eqTrans (hrem_pos.eqSymm.eqTrans r0))
      · ipra_le! with [hjs, hps]

/-- **The fold invariant**, at every step `j`. -/
theorem stage_law (k j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hCop : Γ ⊢[PRAAx] coprimeStages) : Γ ⊢[PRAAx] stageLaw k j := by
  have te : Γ.map Fm.shift ⊢[PRAAx] cyclotomicExact (Syn.shift k) := by
    simpa only [Fm.shift, CyclotomicExactDivides.subst_cyclotomicExact, Syn.shift] using hExact.shift
  have tc : Γ.map Fm.shift ⊢[PRAAx] coprimeStages := by
    simpa only [Fm.shift, subst_coprimeStages] using hCop.shift
  have all : Γ ⊢[PRAAx] .all (stageLaw (Syn.shift k) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial, le_QF _ _, le_QF _ _, trivial⟩) [subst_stageLaw]
    · exact stage_base k
    · exact stage_step (Γ := stageLaw (Syn.shift k) (var 0) :: Γ.map Fm.shift) (Syn.shift k) (var 0)
        te.wk tc.wk Prf.hyp0
  ipra_simpa_inst [subst_stageLaw] using all.allE j

/-! ### Exactness at `m` -/

private theorem exact_at_of_degree_zero {Θ : List (Fm PTm n)} (k : PTm n)
    (hD0 : Θ ⊢[PRAAx] divisorDegree k ≐ zero) : Θ ⊢[PRAAx] exactAt k := by
  refine CyclotomicExactRemainder.sequence_ext _ _ (divisorDegree k) _ _ _ _
    (GaussianRationalMonicReduction.remainder_succ _ _ _ (succ k)) (.eqRefl _) ?_
  ipra_enter [hi] with [hD0]
  exact lt_zero_absurd _ (lt_congr (.eqRefl _) hD0 hi)

/-- **Exactness at `m = k+1` from exactness below `m`.** -/
theorem exact_step (k : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hCop : Γ ⊢[PRAAx] coprimeStages) : Γ ⊢[PRAAx] exactAt k := by
  have top := (Prf.impE (stage_law k (succ k) hExact hCop) (le_refl _)).andE₂
  ipra_cases zero_or_succ k as [hk0, hks] with [top]
  · refine exact_at_of_degree_zero k ?_
    ipra_rw [hk0, divisor_degree_one]
  · exact (Prf.impE top (by ipra_le! with [hks])).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeStage
