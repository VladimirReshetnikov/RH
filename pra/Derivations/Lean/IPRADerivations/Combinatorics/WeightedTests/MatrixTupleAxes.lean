import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCartesian
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # The two coordinate subgroups of simultaneous ranks

Each rank factors as the product of its two coordinate ranks with
the complementary slot set to the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g i : PTm n}

def axisRank (side : Bool) (q p d f i : PTm n) :=
  if side then pairRank q p d f zero i else pairRank q p d f i zero

theorem subst_axisRank {m : ℕ} (σ : Fin n → PTm m) (side : Bool) (q p d f i : PTm n) :
    Syn.subst σ (axisRank side q p d f i) =
      axisRank side (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ f) (Syn.subst σ i) := by
  cases side <;> simp only [axisRank,ite_true,ite_false,Bool.false_eq_true,subst_pairRank,
    ConciseIPRA.PTm.subst_zero]

def axis (side : Bool) : PTm 2 :=
  let u := var 1
  axisRank side (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u)) (var 0)

theorem axis_at (side : Bool) (q p d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 (axis side) i (args q p d f) ≐ axisRank side q p d f i := by
  ipra_eval [axis,args,subst_axisRank]

theorem axis_lt (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (factorModulus side q p) d f)) :
    Γ ⊢[PRAAx] lt (axisRank side q p d f i) (total q p d f) := by
  cases side
  · exact pairRank_lt hq hp hi (Tuple.total_pos d f hp)
  · exact pairRank_lt hq hp (Tuple.total_pos d f hq) hi

theorem axis_other (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (factorModulus (!side) q p) d f)) :
    Γ ⊢[PRAAx] inst2 (factor side) (axisRank (!side) q p d f i) (args q p d f) ≐ zero := by
  refine (factor_at _ _ _ _ _ _).eqTrans ?_
  cases side
  · exact (ranks_pair hq hp (Tuple.total_pos d f hq) hi).andE₁
  · exact (ranks_pair hq hp hi (Tuple.total_pos d f hp)).andE₂

private theorem factor_left_unit (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let a := factorRank side q p d f g
    Γ ⊢[PRAAx] inst2 (Tuple.permutation false) a
      (pairT zero (Tuple.args (factorModulus side q p) d f)) ≐ a := by
  have e := (factor_permutation side false hq hp (total_pos d f hq hp) hg).eqSymm
  ipra_rw [factor_zero side d f hq hp,zero_product hq hp hg] at e using [subst_inst2,subst_factorRank]
  exact e

private theorem factor_right_unit (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let a := factorRank side q p d f g
    Γ ⊢[PRAAx] inst2 (Tuple.permutation false) zero
      (pairT a (Tuple.args (factorModulus side q p) d f)) ≐ a := by
  have e := (factor_permutation side false hq hp hg (total_pos d f hq hp)).eqSymm
  ipra_rw [factor_zero side d f hq hp,permutation_zero hq hp hg] at e using [subst_inst2,subst_factorRank]
  exact e

theorem pairRank_congr (q p d f : PTm n) {a b x y : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ x) (e : Γ ⊢[PRAAx] b ≐ y) :
    Γ ⊢[PRAAx] pairRank q p d f a b ≐ pairRank q p d f x y := by
  ipra_rw [h,e] using [subst_pairRank]

theorem axis_product (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let a (s : Bool) := axisRank s q p d f (factorRank s q p d f g)
    Γ ⊢[PRAAx] inst2 (permutation false) (a (!side)) (pairT (a side) (args q p d f)) ≐ g := by
  have hl := leftRank_lt hq hg
  have hr := rightRank_lt hp hg
  have zl : Γ ⊢[PRAAx] lt zero (Tuple.total q d f) := Tuple.total_pos d f hq
  have zr : Γ ⊢[PRAAx] lt zero (Tuple.total p d f) := Tuple.total_pos d f hp
  cases side
  · refine (permutation_pair false hq hp hl zr zl hr).eqTrans (Prf.eqTrans ?_ (pair_ranks hq hp hg))
    exact pairRank_congr _ _ _ _ (factor_right_unit false hq hp hg) (factor_left_unit true hq hp hg)
  · refine (permutation_pair false hq hp zl hr hl zr).eqTrans (Prf.eqTrans ?_ (pair_ranks hq hp hg))
    exact pairRank_congr _ _ _ _ (factor_left_unit false hq hp hg) (factor_right_unit true hq hp hg)

#print axioms axis_other
#print axioms axis_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
