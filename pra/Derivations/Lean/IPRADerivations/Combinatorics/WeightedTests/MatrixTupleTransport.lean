import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleAxisSection
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation

/-! # Transport and cancellation in one tuple factor -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g h i j : PTm n}

namespace Simultaneous

theorem factor_move (side rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let rank := factorRank side q p d f
    Γ ⊢[PRAAx] rank (inst2 (permutation rev) h (pairT g (args q p d f))) ≐
      Tuple.move rev (factorModulus side q p) d f (rank g) (rank h) :=
  (factor_permutation side rev hq hp hg hh).eqTrans (Tuple.permutation_at _ _ _ _ _ _)

theorem factor_transport (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let rank := factorRank side q p d f
    let mul := Tuple.move false (factorModulus side q p) d f
    let j := inst2 conjugation i (pairT g (args q p d f))
    Γ ⊢[PRAAx] mul (rank g) (rank j) ≐ mul (rank i) (rank g) := by
  intro rank mul j
  have hj := Analysis.GaussianRationalPermutationSum.range_at _ _ _ _
    (permutes_conjugation hq hp hg).andE₁ hi
  have h := Analysis.GaussianRationalPermutationSum.range_at _ _ _ _ (permutes_ranks hq hp hi).andE₁ hg
  refine (factor_move side false hq hp hg hj).eqSymm.eqTrans (Prf.eqTrans ?_
    (factor_move side false hq hp hi hg))
  have e := (congrInst2 (permutation false) (conjugation_at hq hp hg hi)
      (.eqRefl (pairT g (args q p d f)))).eqTrans
    (Analysis.GaussianRationalPermutationSum.inverse_at _ _ _ _ _ (permutes_ranks hq hp hg).andE₂.andE₂.andE₂ h)
  ipra_rw [e] using [subst_factorRank]

end Simultaneous

namespace Tuple

theorem move_assoc (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f))
    (hi : Γ ⊢[PRAAx] lt i (total q d f)) :
    Γ ⊢[PRAAx] move false q d f (move false q d f g h) i ≐
      move false q d f g (move false q d f h i) := by
  have l := code_move false hq (move_lt false hq hg hh) hi
  have r := code_move false hq hg (move_lt false hq hh hi)
  ipra_rw [code_move false hq hg hh] at l using [subst_translate]
  ipra_rw [code_move false hq hh hi] at r using [subst_translate]
  have e := l.eqTrans ((product_assoc hq (code_valid hg) (code_valid hh) (code_valid hi)).eqTrans r.eqSymm)
  refine (index_code (move_lt false hq (move_lt false hq hg hh) hi)).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_index]
  exact index_code (move_lt false hq hg (move_lt false hq hh hi))

theorem move_congr (rev : Bool) (q d f : PTm n) (a : Γ ⊢[PRAAx] g ≐ h)
    (b : Γ ⊢[PRAAx] i ≐ j) : Γ ⊢[PRAAx] move rev q d f g i ≐ move rev q d f h j := by
  ipra_rw [a,b] using [subst_move]

theorem move_cancel (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hi : Γ ⊢[PRAAx] lt i (total q d f))
    (hj : Γ ⊢[PRAAx] lt j (total q d f))
    (e : Γ ⊢[PRAAx] move false q d f g i ≐ move false q d f g j) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine (undo_move false hq hg hi).eqSymm.eqTrans (Prf.eqTrans ?_ (undo_move false hq hg hj))
  ipra_rw [e] using [subst_move]

theorem move_units (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i (total q d f)) :
    Γ ⊢[PRAAx] (move false q d f zero i ≐ i) ⋏ (move false q d f i zero ≐ i) := by
  have a := Simultaneous.axis_lt false hq hq hi
  have r := (Simultaneous.axis_factors false hq hq hi).andE₁
  have z := Simultaneous.factor_zero false d f hq hq
  have left := Simultaneous.factor_move false false hq hq (Simultaneous.total_pos d f hq hq) a
  have right := Simultaneous.factor_move false false hq hq a (Simultaneous.total_pos d f hq hq)
  ipra_rw [Simultaneous.zero_product hq hq a,r,z] at left using [Simultaneous.subst_factorRank,subst_move]
  ipra_rw [Simultaneous.permutation_zero hq hq a,r,z] at right using [Simultaneous.subst_factorRank,subst_move]
  exact .andI left.eqSymm right.eqSymm

theorem reverse_transport (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hi : Γ ⊢[PRAAx] lt i (total q d f))
    (hj : Γ ⊢[PRAAx] lt j (total q d f))
    (e : Γ ⊢[PRAAx] move false q d f g j ≐ move false q d f i g) :
    let t := move true q d f g zero
    Γ ⊢[PRAAx] move false q d f t i ≐ move false q d f j t := by
  intro t
  have ht := move_lt true hq hg (total_pos d f hq)
  have inv : Γ ⊢[PRAAx] move false q d f g t ≐ zero := undo_move true hq hg (total_pos d f hq)
  apply move_cancel hq hg (move_lt false hq ht hi) (move_lt false hq hj ht)
  refine (move_assoc hq hg ht hi).eqSymm.eqTrans (Prf.eqTrans ?_ (move_assoc hq hg hj ht))
  have units := move_units hq hi
  refine (move_congr false q d f inv (.eqRefl i)).eqTrans (units.andE₁.eqTrans (Prf.eqSymm ?_))
  exact (move_congr false q d f e (.eqRefl t)).eqTrans ((move_assoc hq hi hg ht).eqTrans
    ((move_congr false q d f (.eqRefl i) inv).eqTrans units.andE₂))

#print axioms move_assoc
#print axioms reverse_transport
#print axioms Simultaneous.factor_transport

end Tuple
end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
