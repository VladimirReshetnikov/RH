import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleRanks
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Simultaneous tuple ranks and the Cartesian product

Use the second factor as the inner index of each block. The two
maps are inverse on the respective intervals, giving both the
length equality and a permutation for reindexing matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds size_eq)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g i j : PTm n}

def toProduct : PTm 2 :=
  let q := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let d := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  leftRank q p d f (var 0)*Tuple.total p d f + rightRank q p d f (var 0)

def ofProduct : PTm 2 :=
  let q := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let d := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  let M := Tuple.total p d f
  pairRank q p d f (quo (var 0) M) (rem (var 0) M)

theorem toProduct_at (q p d f g : PTm n) :
    Γ ⊢[PRAAx] inst2 toProduct g (args q p d f) ≐
      leftRank q p d f g*Tuple.total p d f + rightRank q p d f g := by
  ipra_eval [toProduct,args,subst_leftRank,subst_rightRank,Tuple.subst_total]

theorem ofProduct_at (q p d f g : PTm n) :
    let M := Tuple.total p d f
    Γ ⊢[PRAAx] inst2 ofProduct g (args q p d f) ≐ pairRank q p d f (quo g M) (rem g M) := by
  dsimp only
  ipra_eval [ofProduct,args,subst_pairRank,Tuple.subst_total,quo,rem]

theorem ofProduct_block (q i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] inst2 ofProduct (i*Tuple.total p d f+j) (args q p d f) ≐ pairRank q p d f i j := by
  have qr := BlockSum.qr_block (i := i) (Common.pos_of_one_le (Tuple.total_pos d f hp)) hj
  refine (ofProduct_at _ _ _ _ _).eqTrans ?_
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_pairRank]

theorem toProduct_pair (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] inst2 toProduct (pairRank q p d f i j) (args q p d f) ≐ i*Tuple.total p d f+j := by
  have e := ranks_pair hq hp hi hj
  exact (toProduct_at _ _ _ _ _).eqTrans (congrAdd (congrMul e.andE₁ (.eqRefl _)) e.andE₂)

theorem embeds_product (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] embeds toProduct ofProduct (total q p d f) (Tuple.total q d f*Tuple.total p d f)
      (args q p d f) := by
  unfold embeds
  ipra_enter [hg] with [hq,hp] using [subst_total,Tuple.subst_total,subst_args,subst_inst2]
  have hj := rightRank_lt hp hg
  ipra_rw [toProduct_at] using [subst_inst2]
  exact .andI (Order.mul_add_lt_mul (leftRank_lt hq hg) hj)
    ((ofProduct_block _ _ hp hj).eqTrans (pair_ranks hq hp hg))

theorem embeds_joint (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] embeds ofProduct toProduct (Tuple.total q d f*Tuple.total p d f) (total q p d f)
      (args q p d f) := by
  unfold embeds
  ipra_enter [hg] with [hq,hp] using [subst_total,Tuple.subst_total,subst_args,subst_inst2]
  ipra_scope g sh Δ shifting [d,f]
  have pos := Common.pos_of_one_le (Tuple.total_pos d' f' hp)
  have hi := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hg)
  have qr := div_mod_at (x := g) pos
  ipra_rw [ofProduct_at] using [subst_inst2]
  exact .andI (pairRank_lt hq hp hi qr.andE₂) ((toProduct_pair hq hp hi qr.andE₂).eqTrans
    ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm))

theorem total_product (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] total q p d f ≐ Tuple.total q d f*Tuple.total p d f :=
  size_eq (embeds_product d f hq hp) (embeds_joint d f hq hp)

theorem permutes_product (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] permutes toProduct ofProduct (total q p d f) (args q p d f) :=
  of_embeddings (embeds_product d f hq hp) (embeds_joint d f hq hp)

#print axioms total_product
#print axioms permutes_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
