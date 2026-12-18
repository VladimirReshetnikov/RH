import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSurvivors
import IPRADerivations.Foundations.FilteredSum
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Summing an initial-column test over the interval of bases

A rank in the packed independent-column enumeration names a unique
frame. The full basis interval has the single-place group order. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular (survivors subst_survivors)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank rank_lt_of_kept)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)
open LeanProofs.IPRA.Foundations.PrefixSum (low low_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i j : PTm n}

def frame (p N i j : PTm n) := sel keep j (pw (pw p N) i) (data p N i)

ipra_subst frame [subst_sel,subst_data]

theorem frame_spec (hj : Γ ⊢[PRAAx] lt j (count p N i)) :
    Γ ⊢[PRAAx] lt (frame p N i j) (pw (pw p N) i) ⋏
      independent p N (matrix p N (frame p N i j)) zero i := by
  have s := sel_spec keep hj
  exact .andI s.andE₁ (of_kept s.andE₂.andE₁)

def indexed (f g : PTm 2) (p N i z y : PTm n) :=
  Fm.all (lt (var 0) (count (Syn.shift p) (Syn.shift N) (Syn.shift i)) ⟶
    inst2 g (var 0) (Syn.shift y) ≐
      inst2 f (frame (Syn.shift p) (Syn.shift N) (Syn.shift i) (var 0)) (Syn.shift z))

ipra_subst indexed [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_frame,subst_count]

theorem indexed_at {f g : PTm 2} {z y : PTm n} (h : Γ ⊢[PRAAx] indexed f g p N i z y)
    (hj : Γ ⊢[PRAAx] lt j (count p N i)) :
    Γ ⊢[PRAAx] inst2 g j y ≐ inst2 f (frame p N i j) z := by
  unfold indexed at h
  ipra_elim h at j with [hj] using [subst_inst2,subst_count,subst_frame]

theorem frameSum_selected {f g : PTm 2} {z y : PTm n}
    (h : Γ ⊢[PRAAx] indexed f g p N i z y) :
    Γ ⊢[PRAAx] ap2 (sumF g) (count p N i) y ≐ frameSum f p N i z := by
  refine Foundations.FilteredSum.rank_sum _ _ _ _ _ _ _ ?_
  ipra_enter [ht,hk] with [h] using [subst_data,rank,subst_indexed]
  have a := indexed_at h (rank_lt_of_kept keep hk ht)
  exact a.eqTrans (congrInst2 _ (sel_rank keep ht hk) (.eqRefl _))

/-- For a basis of rank j, read the packed code of its first i columns. -/
def basisPrefix (p N i j : PTm n) := rem (frame p N N j) (pw (pw p N) i)

ipra_subst basisPrefix [subst_frame]

theorem sum_basis_prefix (f g : PTm 2) (z y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (survivors p N one)) ⟶
       inst2 g (var 0) (Syn.shift y) ≐
         inst2 f (basisPrefix (Syn.shift p) (Syn.shift N) (Syn.shift i) (var 0)) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF g) (survivors p N one) y ≐ completionProduct p N i * frameSum f p N i z := by
  refine (congrAp2 _ (survivors_eq_count hp hn) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (frameSum_low f z hp hi))
  refine frameSum_selected ?_
  unfold indexed
  ipra_enter [hj] with [hp,hn] using [Fermat.subst_prime,subst_count]
  have e := h.allOpen
  simp only [Syn.shift,subst_survivors,one,PTm.subst_succ,PTm.subst_zero] at e
  exact (e.wk.impE (lt_congr (.eqRefl _) (survivors_eq_count hp hn).eqSymm hj)).eqTrans
    (low_at _ _ _ _).eqSymm

#print axioms frame_spec
#print axioms frameSum_selected
#print axioms sum_basis_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
