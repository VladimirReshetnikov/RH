import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramBlocks
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileShift
import IPRADerivations.Foundations.MonusBounds

/-! # Adding the next batch of full columns

At each place the new diagram adds the same length to every row below
the new rank. The old rows vanish above the old rank. Transposing the
new row lengths therefore prepends one batch of full columns and shifts
all remaining columns by exactly the size of this batch. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingBlocks (block_height)
open LeanProofs.IPRA.Analysis.GaussianFillingExtension (aligned three_aligned column_full)
open LeanProofs.IPRA.Combinatorics.Occupancy (prepend three_prepend transpose_shift)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_zero_of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalFillingProductAction (height)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchDiagramPrograms (input rows read subst_input)
open TerminalGainArchLiftDiagrams (size laterColumns subst_laterColumns)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k j i r : PTm n}

theorem size_step (a w : PTm n) (hi : Γ ⊢[PRAAx] lt i (finalRank k (succ j) r)) :
    Γ ⊢[PRAAx] size k r a w (succ j) i ≐ size k r a w j i + laterColumns r := by
  let d := num 5*r+one
  have pos : Γ ⊢[PRAAx] le one d := le_add_left _ _
  have q : Γ ⊢[PRAAx] le (quo (monus i k) d) j := by
    apply Common.le_of_lt_succ
    apply Division.quo_lt_of_lt_mul (succ_eq_add_one _).eqSymm
    refine lt_congr (.eqRefl _) (mul_comm _ _) ?_
    ipra_cases lt_or_le i k as [low,high] with [hi,pos]
    · exact lt_congr (le_of_lt low).eqSymm (.eqRefl _) (le_trans pos
        (le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d (Common.one_le_succ j))))
    · exact Order.monus_lt_of_le_of_lt_add high hi
  unfold size
  ipra_rw [Common.monus_succ_of_le q]
  ipra_ring

theorem size_after (a w : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] le (finalRank k j r) i) : Γ ⊢[PRAAx] size k r a w j i ≐ zero := by
  let d := num 5*r+one
  have head : Γ ⊢[PRAAx] le k i := le_trans (le_add_right _ _) hi
  have q : Γ ⊢[PRAAx] le j (quo (monus i k) d) := by
    apply Division.le_quo_of_mul_le (succ_eq_add_one _).eqSymm
    unfold finalRank at hi
    exact le_monus_of_add_le (le_congr (by ipra_ring) (.eqRefl _) hi)
  unfold le at q
  unfold size
  ipra_rw* [eqb_zero_of_gt (le_trans hk head),lt_bit_zero_of_le head,q,zero_mul,zero_add]

theorem rows_prepend (e h : Bool) (r a b w j : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] prepend (rows e h) (rows e h) (finalRank k j r) (finalRank k (succ j) r)
      (laterColumns r) (pairT zero (pairT j (input k r a b w)))
      (pairT zero (pairT (succ j) (input k r a b w))) := by
  refine .andI (add_le_add₂ (le_refl _) (mul_le_mul_right _ (le_succ_self j))) (.andI ?_ ?_)
  · ipra_enter [hi] using [subst_input,subst_finalRank,subst_laterColumns,subst_inst2]
    exact (read e h _ _ _ _ _ _ _ _).eqTrans ((size_step _ _ hi).eqTrans
      (congrAdd (read e h _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)))
  · ipra_enter [hi] with [hk] using [subst_input,subst_finalRank,subst_inst2]
    exact (read e h _ _ _ _ _ _ _ _).eqTrans (size_after _ _ hk hi)

variable {Δ : List (Fm PTm 1)} {p c : PTm 1}

/-- Every place receives the same number of columns at a later lift. -/
theorem edge_prepend (s : Inputs) (x t j p : PTm 1)
    (hk : Δ ⊢[PRAAx] le one (data s x t one zero).rank) :
    Δ ⊢[PRAAx] prepend rowProgram rowProgram (edgeRank s x t j) (edgeRank s x t (succ j))
      (laterColumns (auxiliaryRank x)) (pairT p (rowData s x t j)) (pairT p (rowData s x t (succ j))) := by
  apply three_prepend
  all_goals exact rows_prepend _ _ _ _ _ _ _ hk

theorem edge_column_full (s : Inputs) (x t j : PTm 1)
    (hk : Δ ⊢[PRAAx] le one (data s x t one zero).rank)
    (hp : Δ ⊢[PRAAx] lt p (fullCount s.leftModulus x))
    (hc : Δ ⊢[PRAAx] lt c (blockWidth s x t))
    (hb : Δ ⊢[PRAAx] lt c (laterColumns (auxiliaryRank x))) :
    let W := blockWidth s x t
    Δ ⊢[PRAAx] height (entry (edgeDiagram s x t (succ j)) (p*W+c)) ≐ edgeRank s x t (succ j) :=
  column_full _ hp hc (edge_prepend s x t j p hk) hb

theorem edge_column_shift (s : Inputs) (x t j : PTm 1)
    (hk : Δ ⊢[PRAAx] le one (data s x t one zero).rank)
    (hp : Δ ⊢[PRAAx] lt p (fullCount s.leftModulus x))
    (hc : Δ ⊢[PRAAx] lt (c+laterColumns (auxiliaryRank x)) (blockWidth s x t)) :
    let W := blockWidth s x t
    let B := laterColumns (auxiliaryRank x)
    Δ ⊢[PRAAx] height (entry (edgeDiagram s x t (succ j)) (p*W+(c+B))) ≐
      height (entry (edgeDiagram s x t j) (p*W+c)) :=
  (block_height _ _ _ _ hp hc).eqTrans ((transpose_shift c (edge_prepend s x t j p hk)).eqTrans
    (block_height _ _ _ _ hp (lt_of_le_of_lt (le_add_right _ _) hc)).eqSymm)

theorem edge_aligned (s : Inputs) (x t j : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Δ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    Δ ⊢[PRAAx] aligned (edgeDiagram s x t j) (edgeDiagram s x t (succ j))
      (fullCount s.leftModulus x) (blockWidth s x t) (laterColumns (auxiliaryRank x)) := by
  have hk := (cofinal s x t one zero zero zero srcF srcG six large (le_refl one)).andE₂.andE₂.andE₂.andE₁
  have fit (e h : Bool) := edge_decreasing e h s x t (succ j) srcF srcG six large hj
  refine three_aligned _ _ _ (rank_step s x t (succ j)) ?_ ?_ ?_
    (fit true false) (fit false true) (fit false false)
  all_goals exact rows_prepend _ _ _ _ _ _ _ hk

#print axioms size_step
#print axioms size_after
#print axioms rows_prepend
#print axioms edge_prepend
#print axioms edge_column_full
#print axioms edge_column_shift
#print axioms edge_aligned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
