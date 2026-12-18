import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenberg
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSliceIdentity

/-! # Joining two Hessenberg matrices along the superdiagonal

Add a single one at the junction of the two diagonal blocks. This
keeps the full superdiagonal equal to one and preserves the first
block as an invariant subspace. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GRH.SpreadSingular (eqb_offset)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d t i j A B : PTm n}

def junction (p d t : PTm n) := pack (eqb (var 2 + var 0) (succ (var 1))) p d t d

def splice (p N d t A B : PTm n) := triangular p N d t A (junction p d t) B

ipra_subst junction [subst_pack]
ipra_subst splice [subst_triangular,subst_junction]

theorem junction_at (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p d (junction p d t) i j ≐ eqb (d+j) (succ i) := by
  refine (pack_at _ _ (le_trans Common.one_le_two hp) hi hj).eqTrans ?_
  have a : Γ ⊢[PRAAx] inst3 (eqb (var 2 + var 0) (succ (var 1))) j i d ≐
      eqb (d+j) (succ i) := by ipra_eval []
  exact (congrAp2 remF a (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_two_le hp) (lt_of_le_of_lt (Common.eqb_le_one _ _) hp))

theorem splice_lt (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ d+t) :
    Γ ⊢[PRAAx] lt (splice p N d t A B) (size p N N) := triangular_lt _ _ _ hp hn

theorem splice_left (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p N (splice p N d t A B) i j ≐ entry p d A i j :=
  (horizontal_left _ _ hp (top_index hn hi) hj).eqTrans (vertical_top _ _ hp hn hi hj)

theorem splice_upper (A B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p N (splice p N d t A B) i (d+j) ≐ eqb (d+j) (succ i) := by
  have u := le_trans Common.one_le_two hp
  exact (horizontal_right _ _ u (vertical_lt _ _ _ u hn) (top_index hn hi)).eqTrans
    ((vertical_top _ _ u hn hi hj).eqTrans (junction_at hp hi hj))

theorem splice_right (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p N (splice p N d t A B) (d+i) (d+j) ≐ entry p t B i j :=
  (horizontal_right _ _ hp (vertical_lt _ _ _ hp hn) (bottom_index hn hi)).eqTrans
    (vertical_bottom _ _ hp hn hi hj)

theorem offset_lt (hn : Γ ⊢[PRAAx] N ≐ d+t) (hi : Γ ⊢[PRAAx] lt i N)
    (a : Γ ⊢[PRAAx] le d i) : Γ ⊢[PRAAx] lt (monus i d) t := by
  ipra_le! with [hn,hi,eq_add_of_le a]

private theorem splice_right_above (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (b : Γ ⊢[PRAAx] hessenberg p t B)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p N (splice p N d t A B) (d+i) (d+j) ≐ eqb (d+j) (succ (d+i)) := by
  refine (splice_right _ _ hp hn (lt_of_lt_of_le ij (le_of_lt hj)) hj).eqTrans
    ((hessenberg_at b ij hj).eqTrans ?_)
  exact (eqb_offset _ _ _).eqSymm.eqTrans (Common.congrEqb (.eqRefl _) (add_succ _ _))

theorem splice_above (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (a : Γ ⊢[PRAAx] hessenberg p d A) (b : Γ ⊢[PRAAx] hessenberg p t B)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry p N (splice p N d t A B) i j ≐ eqb j (succ i) := by
  have u := le_trans Common.one_le_two hp
  ipra_cases (lt_or_le j d) as [left,right] with [hp,u,hn,a,b,ij,hj]
  · exact (splice_left _ _ u hn (lt_of_lt_of_le ij (le_of_lt left)) left).eqTrans (hessenberg_at a ij left)
  have j' := offset_lt hn hj right
  ipra_cases (lt_or_le i d) as [top,bot] with [hp,u,hn,b,ij,right,j']
  · ipra_rw [eq_add_of_le right] using [subst_entry]
    exact splice_upper _ _ hp hn top j'
  have k := offset_lt (eq_add_of_le right) ij bot
  ipra_rw [eq_add_of_le right,eq_add_of_le bot] using [subst_entry]
  exact splice_right_above _ u hn b k j'

theorem splice_hessenberg (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (a : Γ ⊢[PRAAx] hessenberg p d A) (b : Γ ⊢[PRAAx] hessenberg p t B) :
    Γ ⊢[PRAAx] hessenberg p N (splice p N d t A B) := by
  unfold hessenberg hessenbergColumn
  ipra_enter [hj,ij] with [hp,hn,a,b] using [subst_splice,subst_entry,subst_hessenberg]
  exact splice_above hp hn a b ij hj

#print axioms splice_hessenberg

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
