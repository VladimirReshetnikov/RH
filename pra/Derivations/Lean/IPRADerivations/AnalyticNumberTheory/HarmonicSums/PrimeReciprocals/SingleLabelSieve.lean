import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactoredEulerWeight

/-! # The Euler sieve with a single label

Discard the action on labels while keeping the same multiplication
table and cutoff. There is only column zero, so each ordinary prefix
agrees with its reference column. All prime rows may be selected. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted)
open GeneratedModels (theory of_derivation)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalArgmin (eq_le transitive subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_symm)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalOrderLaws (rationalLE_of_add_nonneg)
open RationalPermutationSum (permutes_identity)
open RationalRepresentationOrder (natCode_nonneg_rat)
open WeightedSelection (weight denominator)

variable {M : PRAModel} {x : M.V}

theorem ordinaryPrefix.single (u : PTm 2) (A : PTm 3) (K Z : PTm 1) :
    ordinaryPrefix M x u A one K Z := by
  intro i j k _ hj hk F G hf hg
  have rows : termwiseEq F G k (var 0) (var 0) ∈ theory M x := by
    unfold termwiseEq
    refine (bounded_iff M x _ ?_ k).mpr ?_
    · exact trivial
    intro l hl
    simp only [subst_rationalEq,subst_term,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    have early := ipra_fact [hl,hk] => lt_of_lt_of_le hl hk
    have same := ipra_fact [hj] => congrInst3 A (.eqRefl l)
      (Order.eq_zero_of_lt_one hj) (.eqRefl (var 0))
    by_cases hit : (inst3 A l zero (var 0) ≐ i) ∈ theory M x
    · have both := ipra_fact [same,hit] => same.eqTrans hit
      ipra_derive [a := (hf l early).1 both,b := (hg l early).1 hit]
      exact rationalEq_trans a (rationalEq_symm b)
    · have miss : (inst3 A l j (var 0) ≐ i) ∉ theory M x :=
        fun h => hit (ipra_fact [same,h] => same.eqSymm.eqTrans h)
      ipra_derive [a := (hf l early).2 miss,b := (hg l early).2 hit]
      exact rationalEq_trans a (rationalEq_symm b)
  ipra_derive [rows]
  have eq := rationalEq_of_eq (sum_ext _ _ _ _ _ rows)
  exact .andI
    (transitive (eq_le eq) (rationalLE_of_add_nonneg (natCode_nonneg_rat Z) (rationalEq_refl _)))
    (transitive (eq_le (rationalEq_symm eq))
      (rationalLE_of_add_nonneg (natCode_nonneg_rat Z) (rationalEq_refl _)))

variable {g W u : PTm 2} {A F : PTm 3} {N J r E K X k : PTm 1}

theorem productTable.single (h : productTable M x g W u A F N J r E K X k) :
    productTable M x g zero u (var 1) F N J one E K X k := by
  refine ⟨h.length,fun _ _ _ hj => hj,h.unit,h.size,?_,h.coverage,?_⟩
  · exact fun j _ => of_derivation .nil (.eqRefl j)
  intro t ht
  obtain ⟨_,_,_,_,step,_⟩ := h.factors t ht
  refine ⟨var 0,var 0,zero,of_derivation .nil (permutes_identity one zero),?_,?_⟩
  · exact ⟨step.cancel,step.occupied,step.size,step.cut,step.earlier,
      fun _ j _ _ _ => of_derivation .nil (.eqRefl j)⟩
  · exact fun _ _ => of_derivation .nil (.allI (.impI (.eqRefl _)))

theorem productTable.single_bound {d L C Z : PTm 1}
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (hz : le (num 3*C) Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let X := sieveCutoff one d L C Z
    productTable M x g zero u A F N J one (C*X) K X k →
    (∀ t, lt t N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t y))) ⋏
        le (succ (succ (inst2 g t y))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t y))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J y b) d ∈ theory M x) →
    sorted M x u (C*X) →
    (∀ l, lt l (C*X) ∈ theory M x → le one (inst2 u l y) ∈ theory M x ∧
      lt l (C*inst2 u l y) ∈ theory M x) →
    le (weight g zero N y) (coefficient d one Z * L * denominator g N y) ∈ theory M x := by
  intro y X h small fit cap order bounds
  have raw := productTable.weight_bound cut hd degree size (of_derivation .nil (le_refl one)) hz
    h small fit cap order bounds (ordinaryPrefix.single u A K Z)
  ipra_derive [raw]
  exact le_congr (pw_one _) (congrMul (.eqRefl _) (pw_one _)) raw

#print axioms ordinaryPrefix.single
#print axioms productTable.single
#print axioms productTable.single_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
