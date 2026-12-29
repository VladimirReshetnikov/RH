import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotTranslate

/-! # Reading and resetting one coordinate of a simultaneous column

Undo the tuple and simultaneous permutations on the rank within
the current copy. Two divisions then isolate the marked coordinate
and leave its prefix, suffix and copy number available for reuse. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 28200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalPermutationSum (permuteBlocks blocks_permutes subst_permutes)
open RationalProjectedEnergy.Regular (leftSlotIndex leftSlotIndex_lt slotSection_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t w i : PTm n}

def slotRaw (q p d f k : PTm n) :=
  let z := pairT (Tuple.total p d f) (Tuple.args q d f)
  let u := rem k (Simultaneous.total q p d f)
  inst2 (permuteBlocks Tuple.toPower) (inst2 Simultaneous.toProduct u (Simultaneous.args q p d f)) z

def slotRead (q p d f j k : PTm n) :=
  let M := Tuple.total q d one
  let B := pw M (monus f (succ j))*Tuple.total p d f
  quo (rem (slotRaw q p d f k) (M*B)) B

def slotSeed (q p d f j k : PTm n) :=
  let M := Tuple.total q d one
  let B := pw M (monus f (succ j))*Tuple.total p d f
  let u := slotRaw q p d f k
  slotColumn q p d f j (quo u (M*B)) (rem (rem u (M*B)) B) (quo k (Simultaneous.total q p d f)) zero

ipra_subst slotRaw [subst_inst2,subst_pairT,Tuple.subst_total,Tuple.subst_args,
  Simultaneous.subst_total,Simultaneous.subst_args,rem,subst_ap2]
ipra_subst slotRead [subst_slotRaw,Tuple.subst_total,PTm.subst_monus,quo,rem,subst_ap2]
ipra_subst slotSeed [subst_slotColumn,subst_slotRaw,Tuple.subst_total,Simultaneous.subst_total,
  PTm.subst_monus,quo,rem,subst_ap2]

theorem slotRaw_at (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f)) :
    Γ ⊢[PRAAx] slotRaw q p d f (b*Simultaneous.total q p d f + leftSlotIndex q p d f i) ≐ i := by
  have prod := Simultaneous.permutes_product d f hq hp
  have blocks := blocks_permutes (Tuple.total_pos d f hp) (Tuple.permutes_power d f hq)
  ipra_rw [(Simultaneous.total_product d f hq hp).eqSymm] at blocks using [subst_permutes]
  have qr := BlockSum.qr_block (i := b) (Common.pos_of_one_le (Simultaneous.total_pos d f hq hp))
    (leftSlotIndex_lt hq hp hi)
  have ht := range_at _ _ _ _ blocks.andE₂.andE₁ hi
  have rank := (congrInst2 Simultaneous.toProduct qr.andE₂ (.eqRefl (Simultaneous.args q p d f))).eqTrans
    (inverse_at _ _ _ _ _ prod.andE₂.andE₂.andE₂ ht)
  exact (congrInst2 (permuteBlocks Tuple.toPower) rank
    (.eqRefl (pairT (Tuple.total p d f) (Tuple.args q d f)))).eqTrans
      (inverse_at _ _ _ _ _ blocks.andE₂.andE₂.andE₂ hi)

private theorem reset_congr (q p d f j : PTm n) {r' t' b' b : PTm n}
    (hr : Γ ⊢[PRAAx] r' ≐ r) (ht : Γ ⊢[PRAAx] t' ≐ t) (hb : Γ ⊢[PRAAx] b' ≐ b) :
    Γ ⊢[PRAAx] slotColumn q p d f j r' t' b' zero ≐ slotColumn q p d f j r t b zero := by
  ipra_rw [hr,ht,hb] using [subst_slotColumn]

private theorem slotDigits (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) :
    let k := slotColumn q p d f j r t b w
    Γ ⊢[PRAAx] slotRead q p d f j k ≐ w ⋏ slotSeed q p d f j k ≐ slotColumn q p d f j r t b zero := by
  have inner := Order.mul_add_lt_mul hw ht
  have hi := lt_congr (.eqRefl _) (slotSection_total (d := d) hq hp hj).eqSymm
    (Order.mul_add_lt_mul hr inner)
  have raw := slotRaw_at b hq hp hi
  have copy := BlockSum.qr_block (i := b) (Common.pos_of_one_le (Simultaneous.total_pos d f hq hp))
    (fixedIndex_lt hq hp hj hr ht hw)
  have high := BlockSum.qr_block (i := r) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) inner)) inner
  have low := BlockSum.qr_block (i := w) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)) ht
  have er := (congrAp2 quoF raw (.eqRefl _)).eqTrans high.andE₁
  have tail := (congrAp2 remF raw (.eqRefl _)).eqTrans high.andE₂
  have et := (congrAp2 remF tail (.eqRefl _)).eqTrans low.andE₂
  exact .andI ((congrAp2 quoF tail (.eqRefl _)).eqTrans low.andE₁)
    (reset_congr q p d f j er et copy.andE₁)

theorem slotRead_at (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) :
    Γ ⊢[PRAAx] slotRead q p d f j (slotColumn q p d f j r t b w) ≐ w :=
  (slotDigits b hq hp hj hr ht hw).andE₁

theorem slotSeed_at (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) :
    Γ ⊢[PRAAx] slotSeed q p d f j (slotColumn q p d f j r t b w) ≐ slotColumn q p d f j r t b zero :=
  (slotDigits b hq hp hj hr ht hw).andE₂

#print axioms slotRaw_at
#print axioms slotRead_at
#print axioms slotSeed_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
