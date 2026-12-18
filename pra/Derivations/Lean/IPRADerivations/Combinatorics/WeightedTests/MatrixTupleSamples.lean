import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCardinality
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors

/-! # Cartesian sampling of two filtered matrix groups

Scan the invertible ranks at each modulus independently. The product
of the retained intervals embeds in the simultaneous ranks, and its
image is exactly the pairs retained by both tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec rank_lt_size sel_rank rank_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count subst_count subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g i j x y : PTm n} {K : PTm 2}

def size (K : PTm 2) (q d f x : PTm n) := count K (Tuple.total q d f) x
def pick (K : PTm 2) (q d f x i : PTm n) := sel K i (Tuple.total q d f) x
def position (K : PTm 2) (x y i j M : PTm n) := count K i x * M + count K j y
def data (q p d f x y : PTm n) := pairT (args q p d f) (pairT x y)
def length (K : PTm 2) (q p d f x y : PTm n) := size K q d f x * size K p d f y

ipra_subst size [subst_count,Tuple.subst_total]
ipra_subst pick [subst_sel,Tuple.subst_total]
ipra_subst position [subst_count]
ipra_subst data [subst_args]
ipra_subst length [subst_size]

def locate (K : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let q := fstT (fstT u)
  let p := sndT (fstT u)
  let d := fstT (sndT u)
  let f := sndT (sndT u)
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  let M := size K p d f y
  pairRank q p d f (pick K q d f x (quo (var 0) M)) (pick K p d f y (rem (var 0) M))

def decode (K : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let q := fstT (fstT u)
  let p := sndT (fstT u)
  let d := fstT (sndT u)
  let f := sndT (sndT u)
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  position K x y (leftRank q p d f (var 0)) (rightRank q p d f (var 0)) (size K p d f y)

theorem locate_at (K : PTm 2) (q p d f x y g : PTm n) :
    let M := size K p d f y
    Γ ⊢[PRAAx] inst2 (locate K) g (data q p d f x y) ≐
      pairRank q p d f (pick K q d f x (quo g M)) (pick K p d f y (rem g M)) := by
  dsimp only
  ipra_eval [locate,data,args,subst_pairRank,subst_pick,subst_size,quo,rem]

theorem decode_at (K : PTm 2) (q p d f x y g : PTm n) :
    Γ ⊢[PRAAx] inst2 (decode K) g (data q p d f x y) ≐
      position K x y (leftRank q p d f g) (rightRank q p d f g) (size K p d f y) := by
  ipra_eval [decode,data,args,subst_position,subst_leftRank,subst_rightRank,subst_size]

theorem size_pos (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hx : Γ ⊢[PRAAx] neg (inst2 K zero x ≐ zero)) :
    Γ ⊢[PRAAx] le one (size K q d f x) :=
  lt_congr (rank_zero K x) (.eqRefl _) (rank_lt_size K (Tuple.total_pos d f hq) hx)

theorem locate_spec (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) (hg : Γ ⊢[PRAAx] lt g (length K q p d f x y)) :
    let t := data q p d f x y
    let z := inst2 (locate K) g t
    Γ ⊢[PRAAx] lt z (total q p d f) ⋏ (inst2 (decode K) z t ≐ g) ⋏
      neg (inst2 K (leftRank q p d f z) x ≐ zero) ⋏ neg (inst2 K (rightRank q p d f z) y ≐ zero) := by
  dsimp only
  have nz := Common.pos_of_one_le pos
  have hi := Division.quo_lt_of_lt_mul nz (lt_congr (.eqRefl _) (mul_comm _ _) hg)
  have qr := div_mod_at (x := g) nz
  have a := sel_spec K hi
  have b := sel_spec K qr.andE₂
  have e := ranks_pair hq hp a.andE₁ b.andE₁
  ipra_rw [locate_at] using [subst_inst2,subst_leftRank,subst_rightRank]
  refine .andI (pairRank_lt hq hp a.andE₁ b.andE₁) ?_
  ipra_rw [decode_at] using [subst_inst2,subst_position]
  unfold pick
  ipra_rw [e.andE₁,e.andE₂] using [subst_inst2,subst_position]
  exact .andI ((congrAdd (congrMul a.andE₂.andE₂ (.eqRefl _)) b.andE₂.andE₂).eqTrans
    ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm))
    (.andI a.andE₂.andE₁ b.andE₂.andE₁)

theorem embedding (x : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) :
    Γ ⊢[PRAAx] embeds (locate K) (decode K) (length K q p d f x y)
      (total q p d f) (data q p d f x y) := by
  unfold embeds
  ipra_enter [hg] with [hq,hp,pos] using [subst_length,subst_total,subst_size,subst_data,subst_inst2]
  have z := locate_spec hq hp pos hg
  exact .andI z.andE₁ z.andE₂.andE₁

theorem retained (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) (hg : Γ ⊢[PRAAx] lt g (length K q p d f x y)) :
    let z := inst2 (locate K) g (data q p d f x y)
    Γ ⊢[PRAAx] inst2 (sgB K) (inst2 (factor side) z (args q p d f)) (if side then y else x) ≐ one := by
  dsimp only
  have e := (locate_spec hq hp pos hg).andE₂.andE₂
  ipra_rw [factor_at] using [subst_inst2]
  rw [inst2_sgB]
  cases side
  · exact sg_of_ne e.andE₁
  · exact sg_of_ne e.andE₂

theorem covers
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f))
    (hx : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) (hy : Γ ⊢[PRAAx] neg (inst2 K j y ≐ zero)) :
    let z := position K x y i j (size K p d f y)
    Γ ⊢[PRAAx] lt z (length K q p d f x y) ⋏
      (inst2 (locate K) z (data q p d f x y) ≐ pairRank q p d f i j) := by
  dsimp only
  have a := rank_lt_size K hi hx
  have b := rank_lt_size K hj hy
  have qr := BlockSum.qr_block (i := rank K i x) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) b)) b
  refine .andI (Order.mul_add_lt_mul a b) ((locate_at _ _ _ _ _ _ _ _).eqTrans ?_)
  unfold pick
  unfold position size count
  ipra_rw [qr.andE₁,qr.andE₂,sel_rank K hi hx,sel_rank K hj hy] using [subst_sel,subst_pairRank]

#print axioms embedding
#print axioms retained
#print axioms covers

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples
