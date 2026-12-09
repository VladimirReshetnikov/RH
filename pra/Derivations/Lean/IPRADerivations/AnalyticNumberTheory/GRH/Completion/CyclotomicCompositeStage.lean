import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicCompositeDivides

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

theorem stage_step (k j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hCop : Γ ⊢[PRAAx] coprimeStages) (ih : Γ ⊢[PRAAx] stageLaw k j) :
    Γ ⊢[PRAAx] stageLaw k (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) (succ k) :: Γ
  have hlt : Δ ⊢[PRAAx] lt j (succ k) := Prf.hyp0
  have below : Δ ⊢[PRAAx] le j (succ k) := le_trans (le_succ_self _) Prf.hyp0
  have prev : Δ ⊢[PRAAx] (embed (entry (stage k j) zero) ≐ qone) ⋏
      (le two j ⟶ dividesBinomial (stage k j) k) := .impE ih.wk below
  have leadS : Δ ⊢[PRAAx] embed (entry (stage k j) zero) ≐ qone := prev.andE₁
  have later : Δ ⊢[PRAAx] le two j ⟶ dividesBinomial (stage k j) k := prev.andE₂
  have hjk : Δ ⊢[PRAAx] le j k := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  refine .orE (zero_or_succ j) ?_ ?_
  · -- `j = 0`: the index zero is skipped
    let Θ := (j ≐ zero) :: Δ
    have keep : Θ ⊢[PRAAx] stage k (succ j) ≐ stage k j :=
      (stage_succ _ _ _).eqTrans (RationalArithmetic.select_zero _ _ _
        ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero))
    refine .andI (lead_congr keep.eqSymm leadS.wk) (.impI ?_)
    have h1 : le two (succ j) :: Θ ⊢[PRAAx] lt (succ zero) (succ zero) :=
      le_congr (.eqRefl _) (congrSucc Prf.hyp1) Prf.hyp0
    exact lt_irrefl _ _ h1
  · let Θ := (j ≐ succ (pred j)) :: Δ
    have hjs : Θ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have hj1 : Θ ⊢[PRAAx] le one j := lt_congr (.eqRefl _) hjs.eqSymm (zero_lt_succ _)
    refine .orE (zero_or_succ (rem (succ k) j)) ?_ ?_
    · -- `j ∣ m`: multiply by `Φ_j`
      let Λ := (rem (succ k) j ≐ zero) :: Θ
      have hrem : Λ ⊢[PRAAx] rem (succ k) j ≐ zero := Prf.hyp0
      have hT : Λ ⊢[PRAAx] entry (table k) j ≐ cyclotomicList j := table_entry k j hjk.wk.wk
      have hl : Λ ⊢[PRAAx] pred (length (entry (table k) j)) ≐ pred (length (cyclotomicList j)) :=
        congrPred (congrFst hT)
      have prod : Λ ⊢[PRAAx] product (stage k j) (entry (table k) j) (pred (length (stage k j)))
          (pred (length (entry (table k) j))) ≐ product (stage k j) (cyclotomicList j)
            (pred (length (stage k j))) (pred (length (cyclotomicList j))) := by
        ipra_congr (product (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [Prf.eqRefl (stage k j), hT, Prf.eqRefl (pred (length (stage k j))), hl]
      have hstep : Λ ⊢[PRAAx] stage k (succ j) ≐ productOf (stage k j) (cyclotomicList j) :=
        (stage_succ _ _ _).eqTrans ((RationalArithmetic.select_one _ _ _
          ((Common.congrSg hjs.wk).eqTrans (Signum.sg_succ _))).eqTrans
            ((RationalArithmetic.select_zero _ _ _ ((Common.congrSg hrem).eqTrans Signum.sg_zero)).eqTrans prod))
      have below' : Λ ⊢[PRAAx] lt (pred j) k := le_congr hjs.wk (.eqRefl _) hjk.wk.wk
      have exactPrev : Λ ⊢[PRAAx] exactAt (pred j) := exact_at_of k (pred j) hExact.wk.wk.wk below'
      have hΦj : Λ ⊢[PRAAx] cyclotomicList (succ (pred j)) ≐ cyclotomicList j := by
        ipra_congr (cyclotomicList (var 0) : PTm 1) with [hjs.wk.eqSymm]
      have leadP : Λ ⊢[PRAAx] embed (entry (cyclotomicList j) zero) ≐ qone :=
        lead_congr hΦj (phi_lead (pred j) exactPrev)
      have leadS' : Λ ⊢[PRAAx] embed (entry (stage k j) zero) ≐ qone := leadS.wk.wk
      have hS : Λ ⊢[PRAAx] length (stage k j) ≐ succ (pred (length (stage k j))) :=
        stage_positive k j below.wk.wk
      have hP : Λ ⊢[PRAAx] length (cyclotomicList j) ≐ succ (pred (length (cyclotomicList j))) :=
        phi_positive j
      have he : Λ ⊢[PRAAx] le one (degreeOf (cyclotomicList j)) := phi_degree_positive j hj1.wk
      refine .andI (lead_congr hstep.eqSymm (product_lead _ _ leadS' leadP)) (.impI ?_)
      let Ξ := le two (succ j) :: Λ
      refine divides_congr (hstep.eqSymm.wk : Ξ ⊢[PRAAx] _) ?_
      refine .orE (zero_or_succ (pred j)) ?_ ?_
      · -- `j = 1`: `Φ_1 = X − 1`
        let Ω := (pred j ≐ zero) :: Ξ
        have j1 : Ω ⊢[PRAAx] j ≐ succ zero := hjs.wk.wk.wk.eqTrans (congrSucc Prf.hyp0)
        have hP1 : Ω ⊢[PRAAx] cyclotomicList j ≐ cyclotomicList (succ zero) := by
          ipra_congr (cyclotomicList (var 0) : PTm 1) with [j1]
        have hSj : Ω ⊢[PRAAx] stage k j ≐ stage k (succ zero) := by
          ipra_congr (stage (var 0) (var 1) : PTm 2) with [Prf.eqRefl k, j1]
        have hS1 : Ω ⊢[PRAAx] length (stage k j) ≐ one :=
          (congrFst hSj).eqTrans ((congrFst (CyclotomicFactorPrimeDivisor.stage_one (table k) (succ k))).eqTrans
            (singleton_length _))
        exact first_divides _ _ k hS1 leadS'.wk.wk hP.wk.wk leadP.wk.wk hP1 he.wk.wk
      · -- `j ≥ 2`: the coprimality step
        let Ω := (pred j ≐ succ (pred (pred j))) :: Ξ
        have two_j : Ω ⊢[PRAAx] le two j :=
          le_congr (.eqRefl _) (hjs.wk.wk.wk.eqTrans (congrSucc Prf.hyp0)).eqSymm
            (Common.succ_le_succ (Common.succ_le_succ (zero_le _)))
        have hDS : Ω ⊢[PRAAx] dividesBinomial (stage k j) k := .impE later.wk.wk.wk.wk two_j
        have step : Ω ⊢[PRAAx] stageCoprime k j := coprime_at k j hCop.wk.wk.wk.wk.wk
        have hR : Ω ⊢[PRAAx] phiDivides (stage k j) (cyclotomicList j) k :=
          .impE (.impE (.impE (.impE (.impE step hExact.wk.wk.wk.wk.wk) two_j) hlt.wk.wk.wk.wk)
            hrem.wk.wk) hDS
        exact next_divides _ _ k hS.wk.wk hP.wk.wk leadS'.wk.wk leadP.wk.wk hDS he.wk.wk hR
    · -- `j ∤ m`: the stage does not move
      let Λ := (rem (succ k) j ≐ succ (pred (rem (succ k) j))) :: Θ
      have hrem : Λ ⊢[PRAAx] rem (succ k) j ≐ succ (pred (rem (succ k) j)) := Prf.hyp0
      have keep : Λ ⊢[PRAAx] stage k (succ j) ≐ stage k j :=
        (stage_succ _ _ _).eqTrans (CyclotomicFactorPrimeDivisor.step_keep _ _ _ _
          ((Common.congrSg hjs.wk).eqTrans (Signum.sg_succ _)) ((Common.congrSg hrem).eqTrans (Signum.sg_succ _)))
      refine .andI (lead_congr keep.eqSymm leadS.wk.wk) (.impI ?_)
      let Ξ := le two (succ j) :: Λ
      refine divides_congr (keep.eqSymm.wk : Ξ ⊢[PRAAx] _) (.impE later.wk.wk.wk ?_)
      refine .orE (zero_or_succ (pred j)) ?_ ?_
      · -- `j = 1` divides every `m`
        let Ω := (pred j ≐ zero) :: Ξ
        have j1 : Ω ⊢[PRAAx] j ≐ succ zero := hjs.wk.wk.wk.eqTrans (congrSucc Prf.hyp0)
        have r0 : Ω ⊢[PRAAx] rem (succ k) j ≐ zero :=
          (congrAp2 remF (.eqRefl _) j1).eqTrans (CyclotomicFactorPrimeDivisor.rem_one _)
        have bad : Ω ⊢[PRAAx] succ (pred (rem (succ k) j)) ≐ zero := hrem.wk.wk.eqSymm.eqTrans r0
        exact lt_zero_absurd (i := pred (rem (succ k) j)) _ ((monus_zero _).eqTrans bad)
      · let Ω := (pred j ≐ succ (pred (pred j))) :: Ξ
        exact le_congr (.eqRefl _) (hjs.wk.wk.wk.eqTrans (congrSucc Prf.hyp0)).eqSymm
          (Common.succ_le_succ (Common.succ_le_succ (zero_le _)))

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

/-- **Exactness at `m = k+1` from exactness below `m`.** -/
theorem exact_step (k : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hCop : Γ ⊢[PRAAx] coprimeStages) : Γ ⊢[PRAAx] exactAt k := by
  have top : Γ ⊢[PRAAx] (embed (entry (stage k (succ k)) zero) ≐ qone) ⋏
      (le two (succ k) ⟶ dividesBinomial (stage k (succ k)) k) :=
    .impE (stage_law k (succ k) hExact hCop) (le_refl _)
  refine .orE (zero_or_succ k) ?_ ?_
  · have hD0 : (k ≐ zero) :: Γ ⊢[PRAAx] divisorDegree k ≐ zero := by
      have c : (k ≐ zero) :: Γ ⊢[PRAAx] divisorDegree k ≐ divisorDegree zero := by
        ipra_congr (divisorDegree (var 0) : PTm 1) with [Prf.hyp0]
      exact c.eqTrans divisor_degree_one
    exact CyclotomicExactLevel.exact_at_of_degree_zero k hD0
  · have two_m : (k ≐ succ (pred k)) :: Γ ⊢[PRAAx] le two (succ k) :=
      le_congr (.eqRefl _) (congrSucc Prf.hyp0).eqSymm (Common.succ_le_succ (Common.succ_le_succ (zero_le _)))
    exact (Prf.impE top.andE₂.wk two_m).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeStage
