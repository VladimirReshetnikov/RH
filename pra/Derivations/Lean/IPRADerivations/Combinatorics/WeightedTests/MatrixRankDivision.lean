import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrigin
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse

/-! # Reindexing by the first argument of a relative group element

For fixed `g`, the map `i ↦ i⁻¹ g` permutes the retained matrix ranks.
Its inverse is `j ↦ g j⁻¹`. We check the composite on the original
index and use finiteness to get the other inverse law. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange inverseLaw range_at inverse_at subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes right_of_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i a b g : PTm n}

/-- Pull an inverse translation through the first factor of a product. -/
theorem permutation_mixed (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (ha : Γ ⊢[PRAAx] lt a (total q p d f))
    (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    let u := args q p d f
    let mul := fun x y => inst2 (permutation false) y (pairT x u)
    let inv := fun x y => inst2 (permutation true) y (pairT x u)
    Γ ⊢[PRAAx] inv i (mul a b) ≐ mul (inv i a) b := by
  intro u mul inv
  have pi := permutes_ranks hq hp hi
  have pa := permutes_ranks hq hp ha
  have hia := range_at _ _ _ _ pi.andE₂.andE₁ ha
  have hab := range_at _ _ _ _ pa.andE₁ hb
  have back : Γ ⊢[PRAAx] mul i (inv i a) ≐ a := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ ha
  have e : Γ ⊢[PRAAx] inv (inv i a) (inv i (mul a b)) ≐ b :=
    (permutation_compose hq hp hi hia hab).eqSymm.eqTrans
      ((congrInst2 _ (.eqRefl _) (Common.congrPairT back (.eqRefl u))).eqTrans
        (inverse_at _ _ _ _ _ pa.andE₂.andE₂.andE₁ hb))
  exact (inverse_at _ _ _ _ _ (permutes_ranks hq hp hia).andE₂.andE₂.andE₂
    (range_at _ _ _ _ pi.andE₂.andE₁ hab)).eqSymm.eqTrans (congrInst2 _ e (.eqRefl _))

def relativeIndex : PTm 2 :=
  inst2 (permutation true) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def restoreIndex : PTm 2 :=
  inst2 (permutation false) (inst2 (permutation true) zero (pairT (var 0) (sndT (var 1)))) (var 1)

theorem relativeIndex_at (i g u : PTm n) :
    Γ ⊢[PRAAx] inst2 relativeIndex i (pairT g u) ≐ inst2 (permutation true) g (pairT i u) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g u] relativeIndex ≐ _
  simp only [relativeIndex,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2,subst_pairT]

theorem restoreIndex_at (j g u : PTm n) :
    Γ ⊢[PRAAx] inst2 restoreIndex j (pairT g u) ≐
      inst2 (permutation false) (inst2 (permutation true) zero (pairT j u)) (pairT g u) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT g u] restoreIndex ≐ _
  simp only [restoreIndex,subst_inst2,subst_pairT,subst_sndT,Syn.subst_var,ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2,subst_pairT]

theorem relative_restore (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 restoreIndex (inst2 relativeIndex i (pairT g u)) (pairT g u) ≐ i := by
  intro u
  let inv := fun x y => inst2 (permutation true) y (pairT x u)
  have pi := permutes_ranks hq hp hi
  have hr := range_at _ _ _ _ pi.andE₂.andE₁ hg
  have e : Γ ⊢[PRAAx] inv i i ≐ zero :=
    (congrInst2 _ (permutation_zero hq hp hi).eqSymm (.eqRefl _)).eqTrans
      (inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₁ (total_pos d f hq hp))
  have prod := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ hg
  have law : Γ ⊢[PRAAx] inv g i ≐ inv (inv i g) zero :=
    (congrInst2 _ (.eqRefl i) (Common.congrPairT prod.eqSymm (.eqRefl u))).eqTrans
      ((permutation_compose hq hp hi hr hi).eqTrans (congrInst2 _ e (.eqRefl _)))
  refine (congrInst2 _ (relativeIndex_at i g u) (.eqRefl _)).eqTrans ((restoreIndex_at _ _ _).eqTrans ?_)
  exact (congrInst2 _ law.eqSymm (.eqRefl _)).eqTrans
    (inverse_at _ _ _ _ _ (permutes_ranks hq hp hg).andE₂.andE₂.andE₂ hi)

theorem permutes_relative (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] permutes relativeIndex restoreIndex (total q p d f) (pairT g (args q p d f)) := by
  have range : Γ ⊢[PRAAx] boundedRange relativeIndex (total q p d f) (pairT g (args q p d f)) := by
    unfold boundedRange
    ipra_enter [hi] with [hq,hp,hg] using [subst_total,subst_args,subst_inst2]
    exact lt_congr (relativeIndex_at _ _ _).eqSymm (.eqRefl _)
      (range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hg)
  have left : Γ ⊢[PRAAx] inverseLaw relativeIndex restoreIndex (total q p d f) (pairT g (args q p d f)) := by
    unfold inverseLaw
    ipra_enter [hi] with [hq,hp,hg] using [subst_total,subst_args,subst_inst2]
    exact relative_restore hq hp hg hi
  refine .andI range (.andI ?_ (.andI left ?_))
  · unfold boundedRange
    ipra_enter [hi] with [range,left] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
    exact (right_of_left range left hi).andE₁
  · unfold inverseLaw
    ipra_enter [hi] with [range,left] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
    exact (right_of_left range left hi).andE₂

#print axioms permutation_mixed
#print axioms permutes_relative

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
