import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTurnTable

/-! Prove the separation condition for the relative matrix
program. The local list counts distinct projections. Thus we
only need to identify a single slice of the relative matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem matrix_entry (M : PTm 3) (p N x y i j : PTm n)
    (eq : Γ ⊢[PRAAx] sameMatrix M p N x y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (inst3 M i j x) p ≐ rem (inst3 M i j y) p := by
  have row : Γ ⊢[PRAAx] equalMod (rowB M) p N (pairT i x) (pairT i y) := by
    ipra_elim eq at i with [hi] using [sameMatrix,subst_equalMod]
  ipra_rw [← SpreadKrylov.row_at M i j x, ← SpreadKrylov.row_at M i j y]
  ipra_elim row at j with [hj] using [equalMod]

theorem turn_position (V : PTm 2) (U : PTm 3) (p r k s d l v a b i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    let z := key p r k s d l v
    let N := dimension r k
    (Γ ⊢[PRAAx] sameMatrix (turnTable V U) p N (pairT a z) (pairT b z)) →
    (Γ ⊢[PRAAx] cell p N (turn V U p N s z a) l i j ≐ cell p N (turn V U p N s z b) l i j) := by
  intro z N eq
  have x := from_block r k i hi
  have y := from_block r k j hj
  have e := matrix_entry _ _ _ _ _ _ _ eq x.andE₁ y.andE₁
  unfold z at e
  ipra_rw [turn_entry,turn_entry] at e using [subst_blockCell]
  unfold blockCell at e
  ipra_rw [x.andE₂,y.andE₂] at e using [subst_cell]
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂.eqSymm.eqTrans
    (e.eqTrans (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂)

theorem turn_slice (V : PTm 2) (U : PTm 3) (p r k s d l v a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    let z := key p r k s d l v
    let N := dimension r k
    (Γ ⊢[PRAAx] sameMatrix (turnTable V U) p N (pairT a z) (pairT b z)) →
    (Γ ⊢[PRAAx] slice p N l (turn V U p N s z a) ≐ slice p N l (turn V U p N s z b)) := by
  intro z N eq
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  unfold N z at eq ⊢
  refine matrix_of_columns _ _ _ _ _ hp hn ?_
  unfold columnsAgree
  ipra_enter [hj] with [hp,eq] using [subst_dimension,subst_turn,subst_column,subst_key,subst_sameMatrix]
  refine same_column _ _ _ _ _ _ hp ?_
  unfold columnEqual
  ipra_enter [hi] with [hp,eq,hj] using [subst_dimension,subst_turn,subst_cell,subst_key,subst_sameMatrix]
  exact turn_position _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi hj eq

theorem distinct_at (V : PTm 2) (U : PTm 3) (p r k s d l i j : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i (lengthAt (pairT l (query p r k s d))))
    (hj : Γ ⊢[PRAAx] lt j (lengthAt (pairT l (query p r k s d)))) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    let z := placeKey V p N (r+r) t i
    Γ ⊢[PRAAx] SpreadKrylov.distinctPair (turnTable V U) (rows U) p N z i j := by
  intro t N z
  let v := firstWord V p N t i
  have hb := (pair_spec V U p N (r+r) t i f.andE₁ hi).andE₁
  unfold SpreadKrylov.distinctPair
  ipra_enter [w,m] with [f,hl,hi,hj,hb]
  have e := turn_slice V U p r k s d l v i j f.andE₁ m
  exact turn_injective V U p r k s d l v i j f hl hi hj hb w e

theorem separate (V : PTm 2) (U : PTm 3) (p r k s d l i : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i (lengthAt (pairT l (query p r k s d)))) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    Γ ⊢[PRAAx] separatesAt (turnTable V U) V (rows U) p N (r+r) t (placeKey V p N (r+r) t i) (lengthAt t) i := by
  dsimp only [separatesAt]
  ipra_enter [hj,_eq] with [f,hl,hi] using [subst_distinctPair,subst_lengthAt,subst_placeKey,
    subst_dimension,subst_query,subst_field]
  exact distinct_at _ _ _ _ _ _ _ _ _ _ f hl hi hj

#print axioms turn_position
#print axioms turn_slice
#print axioms separate

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
