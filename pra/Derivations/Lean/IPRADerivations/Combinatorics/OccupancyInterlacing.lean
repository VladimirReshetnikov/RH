import IPRADerivations.Combinatorics.OccupancyTranspose
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.ThreeBlocks

/-! # Interlacing rows and heights of the transpose

Count the rows reaching a given column. Matching rows at equal indices
gives one bound. Matching each row after the first to its predecessor
gives the other, with at most one unmatched row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (lt_bit_zero_of_le lt_bit_one_iff lt_bit_le_one)
open LeanProofs.IPRA.Foundations.ThreeBlocks (body data subst_data first middle last)
open private bit_at from IPRADerivations.Combinatorics.OccupancyTranspose

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y i j : PTm n} {f g : PTm 2}

def interlaced (f g : PTm 2) (N x y : PTm n) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶
    le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)) ⋏
    (lt (succ (var 0)) (Syn.shift N) ⟶
      le (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))))

ipra_subst interlaced

private theorem row_le (c : PTm n) (h : Γ ⊢[PRAAx] le (inst2 f i x) (inst2 g j y)) :
    Γ ⊢[PRAAx] le (inst2 (rowB (initial f)) i (pairT c x))
      (inst2 (rowB (initial g)) j (pairT c y)) := by
  refine le_congr (bit_at _ _ _ _).eqSymm (bit_at _ _ _ _).eqSymm ?_
  ipra_cases lt_or_le c (inst2 f i x) as [hit,miss] with [h]
  · exact le_congr (.eqRefl _) ((lt_bit_one_iff _ _).iffMpr (lt_of_lt_of_le hit h)).eqSymm
      (lt_bit_le_one _ _)
  · exact Common.le_of_eq_zero (lt_bit_zero_of_le miss)

theorem transpose_interlaced (c : PTm n) (h : Γ ⊢[PRAAx] interlaced f g N x y) :
    let H := inst2 (transpose f) c (pairT N x)
    let K := inst2 (transpose g) c (pairT N y)
    Γ ⊢[PRAAx] le K H ⋏ le H (succ K) := by
  dsimp only [transpose]
  ipra_rw [oB_at,oB_at]
  apply Prf.andI
  · apply sum_le_params
    ipra_enter [hi]
    exact row_le _ (h.allOpen.wk.impE hi).andE₁
  · refine le_trans (prefix_le _ _ (Common.le_succ_pred N)) ?_
    ipra_rw [sum_shift]
    have head := le_congr (bit_at (Γ := Γ) f c zero x).eqSymm (.eqRefl _) (lt_bit_le_one _ _)
    refine le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ head (le_trans ?_ (prefix_le _ _ (Common.predecessor_le N))))
    apply sum_le_params
    ipra_enter [hi]
    rw [inst2_shiftBody]
    have inside := lt_of_lt_of_le hi (Common.predecessor_le _)
    have pos := le_trans (Common.one_le_succ _) inside
    have next := lt_of_le_of_lt hi (Common.pred_lt (Common.pos_of_one_le pos))
    exact row_le _ ((h.allOpen.wk.impE inside).andE₂.impE next)

theorem three_interlaced {f' g' h h' : PTm 2} (p a b : PTm n)
    (hf : Γ ⊢[PRAAx] interlaced f f' N x y)
    (hg : Γ ⊢[PRAAx] interlaced g g' N x y)
    (hh : Γ ⊢[PRAAx] interlaced h h' N x y) :
    Γ ⊢[PRAAx] interlaced (body f g h) (body f' g' h') N
      (pairT p (data a b x)) (pairT p (data a b y)) := by
  unfold interlaced
  ipra_enter [hi] using [subst_data,subst_inst2]
  ipra_scope i _ _ shifting [a,b,p,x,y]
  have qf := hf.allOpen.wk.impE hi
  have qg := hg.allOpen.wk.impE hi
  have qh := hh.allOpen.wk.impE hi
  ipra_cases lt_or_le p' a' as [lo,ge] with [qf,qg,qh]
  · have right := (first f' g' h' i b' y' lo).eqSymm
    have left (k : PTm (n+1)) := (first f g h k b' x' lo).eqSymm
    exact .andI (le_congr right (left i) qf.andE₁)
      (.impI (le_congr (left (succ i)).wk right.wk (qf.andE₂.wk.impE .hyp0)))
  · ipra_cases lt_or_le p' (a'+b') as [mi,hi'] with [ge,qg,qh]
    · have right := (middle f' g' h' i y' ge mi).eqSymm
      have left (k : PTm (n+1)) := (middle f g h k x' ge mi).eqSymm
      exact .andI (le_congr right (left i) qg.andE₁)
        (.impI (le_congr (left (succ i)).wk right.wk (qg.andE₂.wk.impE .hyp0)))
    · have right := (last f' g' h' i y' hi').eqSymm
      have left (k : PTm (n+1)) := (last f g h k x' hi').eqSymm
      exact .andI (le_congr right (left i) qh.andE₁)
        (.impI (le_congr (left (succ i)).wk right.wk (qh.andE₂.wk.impE .hyp0)))

#print axioms subst_interlaced
#print axioms row_le
#print axioms transpose_interlaced
#print axioms three_interlaced

end LeanProofs.IPRA.Combinatorics.Occupancy
