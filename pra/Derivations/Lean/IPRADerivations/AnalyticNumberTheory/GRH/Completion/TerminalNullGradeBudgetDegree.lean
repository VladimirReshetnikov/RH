import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetKronecker

/-! Adding the multiplicities of a mixed record gives precisely its
outer degree plus one, also when the ledger has colliding slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
local notation "ctx" => TerminalRateAccount.item

open TerminalFillingKronecker (totalDegree merge_counts_total_degree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_degree (N i : PTm n) :
    Γ ⊢[PRAAx] totalDegree (pointPowers N i zero) N ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hj] using [subst_pointPowers]
  rw [degree_body_at]
  exact (point_powers_at _ _ _ _ hj).eqTrans (mul_zero _)

theorem degree_congr (N : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] totalDegree x N ≐ totalDegree y N := by
  ipra_rw [h] using [totalDegree,subst_ap2]

private theorem degree_at_zero (N i q : PTm n) (h : Γ ⊢[PRAAx] q ≐ zero) :
    Γ ⊢[PRAAx] totalDegree (pointPowers N i q) N ≐ q := by
  ipra_rw [h] using [totalDegree,subst_ap2,subst_pointPowers]
  exact zero_degree _ _

variable {M : PRAModel} {v : M.V}

theorem ledger_matches (gen : Generated M v) (f : PTm 2) (N x k A : PTm 1)
    (h : ∀ i : PTm 1, lt i k ∈ theory M v → (totalDegree (inst2 f i x) N ≐ entry A i) ∈ theory M v) :
    (totalDegree (ledger f N x k) N ≐ totalDegree A k) ∈ theory M v := by
  let u := params N (units N) x
  have all : Fm.all (lt (var 0) (Syn.shift k) ⟶ inst2 (assess f) (var 0) (Syn.shift u) ≐
      inst2 degreeBody (var 0) (Syn.shift A)) ∈ theory M v := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,subst_lt,Fm.subst_eq,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero,degree_body_at,subst_entry]
    intro i hi
    have z := prepend (h i hi) (by simp [Uses] : Uses (theory M v) [])
    exact close (maximal M v) z ((assess_at f N (units N) x i).eqTrans
      ((degree_charge _ _).eqSymm.eqTrans (ctx z 0)))
  have z := prepend all (by simp [Uses] : Uses (theory M v) [])
  exact close (maximal M v) z ((degree_ledger f N x k).eqTrans
    (sum_congr_bounded _ _ _ _ _ (ctx z 0)))

theorem fibre_degree (gen : Generated M v) (Q b s h i C N : PTm 1)
    (hs : lt s Q ∈ theory M v) (hi : lt i b ∈ theory M v) (hh : lt h N ∈ theory M v)
    (active : placed b C N (theory M v)) :
    (totalDegree (fibre Q b s h i (entry C (succ h))) (slotCount Q b) ≐
      totalDegree (entry C (succ h)) (succ h)) ∈ theory M v := by
  let A := entry C (succ h)
  refine ledger_matches gen fibreBody _ (fibreData Q b s h i A) _ _ ?_
  intro k hk
  rcases active h hh k hk with hh' | hz
  · have z := prepend hs (prepend hh' (prepend hk (prepend hi
      (by simp [Uses] : Uses (theory M v) []))))
    exact close (maximal M v) z ((degree_congr _ (fibre_at _ _ _ _ _ _ _)).eqTrans
      (point_degree _ _ _ (column_slot_lt _ _ _ _ _ _ (ctx z 0) (ctx z 1) (ctx z 2) (ctx z 3))))
  · have z := prepend hz (by simp [Uses] : Uses (theory M v) [])
    refine close (maximal M v) z ((degree_congr _ (fibre_at _ _ _ _ _ _ _)).eqTrans ?_)
    exact degree_at_zero _ _ _ (ctx z 0)

theorem pattern_degree (gen : Generated M v) (Q b s i C N : PTm 1)
    (hs : lt s Q ∈ theory M v) (hi : lt i b ∈ theory M v) (active : placed b C N (theory M v)) :
    (totalDegree (pattern Q b s i C N) (slotCount Q b) ≐ outerDegree C N) ∈ theory M v := by
  refine ledger_matches gen patternBody _ (patternData Q b s i C) N (heightDegrees C N) ?_
  intro h hh
  have z := prepend (fibre_degree gen _ _ _ _ _ _ _ hs hi hh active)
    (prepend hh (by simp [Uses] : Uses (theory M v) []))
  exact close (maximal M v) z ((degree_congr _ (pattern_at _ _ _ _ _ _)).eqTrans
    ((ctx z 0).eqTrans (height_degree_at _ _ _ (ctx z 1)).eqSymm))

theorem mixed_degree (gen : Generated M v) (Q b s t i C N g j : PTm 1)
    (hs : lt s Q ∈ theory M v) (ht : lt t Q ∈ theory M v) (hi : lt i b ∈ theory M v)
    (hg : lt (succ g) b ∈ theory M v) (hj : lt j (succ g) ∈ theory M v)
    (active : placed b C N (theory M v)) :
    (totalDegree (mixed Q b s t i C N g j) (slotCount Q b) ≐ outerDegree C N + one) ∈ theory M v := by
  have z := prepend (pattern_degree gen Q b s i C N hs hi active)
    (prepend ht (prepend hg (prepend hj (prepend hi (by simp [Uses] : Uses (theory M v) [])))))
  exact close (maximal M v) z ((merge_counts_total_degree _ _ _).eqTrans
    (congrAdd (ctx z 0) (point_degree _ _ _
      (column_slot_lt _ _ _ _ _ _ (ctx z 1) (ctx z 2) (ctx z 3) (ctx z 4)))))

#print axioms zero_degree
#print axioms degree_congr
#print axioms ledger_matches
#print axioms fibre_degree
#print axioms pattern_degree
#print axioms mixed_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
