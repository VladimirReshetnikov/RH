import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableLabel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalZeroPadding
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDivisionSearch
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ProgrammedEulerWeight

/-! # Comparing reciprocal prefixes before padding

At stage zero every occupied position survives. The label alone determines
its row, and extending a prefix beyond the occupied list leaves its sum unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (ordinary)
open GaussianEuclideanDistanceName (fraction)
open GeneratedModels (theory mem_or_iff mem_imp_iff)
open GeneratedModels.TermHull (bounded_iff)
open HarmonicUpper.Division (stop live_iff)
open ModelCompleteness (PRAModel)
open RationalArithmetic (select_zero)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMask (pick)
open RationalSumTable (labelTest label_test masked masked_at terms terms_at)
open RationalSumZero (zeroTail drop_tail)
open RationalTwoSidedGap (gap transport)

def ordinaryPrefix (M : PRAModel) (x : M.V) (u : PTm 2) (A : PTm 3) (r K Z : PTm 1) : Prop :=
  ∀ i j k, lt i r ∈ theory M x → lt j r ∈ theory M x → le k K ∈ theory M x →
    ∀ F G : PTm 2,
      (∀ l, lt l K ∈ theory M x → pick M x ((inst3 A l j (var 0) ≐ i) ∈ theory M x)
        (inst2 F l (var 0)) (inst2 (ordinary u) l (var 0))) →
      (∀ l, lt l K ∈ theory M x → pick M x ((inst3 A l zero (var 0) ≐ i) ∈ theory M x)
        (inst2 G l (var 0)) (inst2 (ordinary u) l (var 0))) →
      gap (sum F k (var 0)) (sum G k (var 0)) (fraction Z one) ∈ theory M x

variable {M : PRAModel} {x : M.V} {u : PTm 2} {A : PTm 3} {r K Z : PTm 1}

private theorem live_zero (B : PTm 3) (E K J l : PTm 1) :
    lt zero (inst2 (stop B E K J) l (var 0)) ∈ theory M x ↔ lt l K ∈ theory M x := by
  rw [live_iff B E K l (by ipra_derive []; exact zero_le J)]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro t ht
  exact False.elim (show Fm.bot ∈ theory M x from ipra_fact [ht] => lt_zero_absurd _ ht)

private theorem padded_sum (u : PTm 2) (A B : PTm 3) (E J i j : PTm 1) {k : PTm 1}
    (hk : le K k ∈ theory M x) :
    let F := terms (masked (labelTest (stop B E K J) A) (ordinary u)) zero i j
    (sum F k (var 0) ≐ sum F K (var 0)) ∈ theory M x := by
  intro F
  have tail : zeroTail F K k (var 0) ∈ theory M x := by
    rw [zeroTail,bounded_iff M x]
    case q => exact ⟨trivial,trivial⟩
    simp only [Fm.subst_imp,Fm.subst_eq,subst_le,subst_inst2,subst_scalarZero,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,mem_imp_iff]
    intro l _ late
    have test := label_test M x (stop B E K J) A zero i j l
    rw [live_zero] at test
    have off : lt l K ∉ theory M x := by
      intro early
      exact (show Fm.bot ∈ theory M x from ipra_fact [late,early] => le_lt_absurd _ late early)
    unfold F
    rw [terms_at,masked_at]
    ipra_derive [e := test.2 (fun h => off h.1)]
    exact select_zero _ _ _ e
  exact ipra_fact [hk,tail] => drop_tail F K k (var 0) hk tail

theorem ordinaryPrefix.comparison (h : ordinaryPrefix M x u A r K Z) (B : PTm 3) (E J : PTm 1) :
    prefixComparison M x u (labelTest (stop B E K J) A) r E Z := by
  intro i j k hi hj _
  let R := terms (masked (labelTest (stop B E K J) A) (ordinary u)) zero i
  have reads (c l : PTm 1) (hl : lt l K ∈ theory M x) :
      pick M x ((inst3 A l c (var 0) ≐ i) ∈ theory M x)
        (inst2 (R c) l (var 0)) (inst2 (ordinary u) l (var 0)) := by
    have test := label_test M x (stop B E K J) A zero i c l
    rw [live_zero,and_iff_right hl] at test
    exact test.pick_term (ordinary u)
  have bound (t : PTm 1) (ht : le t K ∈ theory M x) :=
    h i j t hi hj ht (R j) (R zero) (reads j) (reads zero)
  have cases : (lt k K ⋎ le K k) ∈ theory M x := by ipra_derive []; exact lt_or_le _ _
  rcases mem_or_iff.mp cases with early | late
  · exact bound k (ipra_fact [early] => le_of_lt early)
  · ipra_derive [a := padded_sum u A B E J i j late, b := padded_sum u A B E J i zero late,
      endgap := bound K (by ipra_derive []; exact le_refl K)]
    exact transport (rationalEq_of_eq a.eqSymm) (rationalEq_of_eq b.eqSymm) (rationalEq_refl _) endgap

#print axioms ordinaryPrefix.comparison

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
