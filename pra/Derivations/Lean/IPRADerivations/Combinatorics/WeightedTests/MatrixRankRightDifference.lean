import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation

/-! # The right difference of two simultaneous ranks

The rank of y x⁻¹ transforms by conjugation under simultaneous left
translation. At x = g⁻¹ y it recovers g. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j g : PTm n}

def rightDifference (x y u : PTm n) := inst2 restoreIndex x (pairT y u)

ipra_subst rightDifference [subst_inst2]

theorem rightDifference_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    Γ ⊢[PRAAx] lt (rightDifference i j (args q p d f)) (total q p d f) :=
  range_at _ _ _ _ (permutes_relative hq hp hj).andE₂.andE₁ hi

theorem rightDifference_recover (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] rightDifference (inst2 (permutation true) j (pairT g u)) j u ≐ g := by
  intro u
  exact (congrInst2 _ (relativeIndex_at g j u).eqSymm (.eqRefl _)).eqTrans (relative_restore hq hp hj hg)

theorem rightDifference_translate (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    let read := fun x y => inst2 (permutation true) y (pairT x u)
    Γ ⊢[PRAAx] rightDifference (read g i) (read g j) u ≐
      inst2 conjugation (rightDifference i j u) (pairT g u) := by
  intro u read
  let x := rightDifference i j u
  let y := inst2 (permutation false) g (pairT x u)
  let c := inst2 conjugation x (pairT g u)
  have hx := rightDifference_lt hq hp hi hj
  have hy := range_at _ _ _ _ (permutes_ranks hq hp hx).andE₁ hg
  have hc := range_at _ _ _ _ (permutes_conjugation hq hp hg).andE₁ hx
  have e : Γ ⊢[PRAAx] read x j ≐ i :=
    (relativeIndex_at x j u).eqSymm.eqTrans
      (inverse_at _ _ _ _ _ (permutes_relative hq hp hj).andE₂.andE₂.andE₂ hi)
  have z : Γ ⊢[PRAAx] read c (read g j) ≐ read g i :=
    (congrInst2 _ (.eqRefl _) (Common.congrPairT (conjugation_at hq hp hg hx) (.eqRefl _))).eqTrans
      ((permutation_difference true hq hp hg hy hj).eqTrans
        ((permutation_compose hq hp hx hg hj).eqTrans (congrInst2 _ e (.eqRefl _))))
  exact (congrInst2 _ z.eqSymm (.eqRefl _)).eqTrans (rightDifference_recover hq hp hc
    (range_at _ _ _ _ (permutes_ranks hq hp hg).andE₂.andE₁ hj))

#print axioms rightDifference_recover
#print axioms rightDifference_translate

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
