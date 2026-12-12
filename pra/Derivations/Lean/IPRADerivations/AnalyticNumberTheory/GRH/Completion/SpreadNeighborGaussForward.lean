import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSymmetric

/-! Test the frequency-weighted matrix directly against the
ordinary unit columns. The polar comparison uses the same probe
word and requires no lift to a larger modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

def ordinary (A : System) (V : PTm 2) (i j x : PTm n) :=
  forward A.T (inst1 A.q x) (inst1 A.d x) (inst1 A.f x)
    (inst1 A.r x) (inst2 V i x) (inst1 A.z x) j

def dual (A : System) (V : PTm 2) (m i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rem (ordinary A V (Syn.shift i) (var 0) (Syn.shift x)) (inst1 A.q (Syn.shift x)) ≐
      rem (eqb (Syn.shift i) (var 0)) (inst1 A.q (Syn.shift x)))

def inverse (A : System) (V : PTm 2) (m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (inst2 V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
      dual A V (Syn.shift m) (var 0) (Syn.shift x))

ipra_subst ordinary [subst_forward]
ipra_subst dual [subst_ordinary,Syn.subst_shift,Syn.shift_subst]
ipra_subst inverse [System.subst_size,subst_dual,Syn.subst_shift,Syn.shift_subst]

theorem axis_at {T : PTm 2} {d f j x : PTm n} (h : Γ ⊢[PRAAx] selfAdjoint T d f x)
    (hj : Γ ⊢[PRAAx] lt j d) : Γ ⊢[PRAAx] traceAxis T d f j x := by
  ipra_elim h at j with [hj] using [selfAdjoint,subst_traceAxis]

theorem of_dual (A : System) (V : PTm 2) (m i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hd : Γ ⊢[PRAAx] le m (inst1 A.d x))
    (s : Γ ⊢[PRAAx] selfAdjoint A.T (inst1 A.d x) (inst1 A.f x) (inst1 A.z x))
    (h : Γ ⊢[PRAAx] dual A V m i x) :
    Γ ⊢[PRAAx] row A V m i x := by
  unfold row
  ipra_enter [hj] with [hq,hd,s] using [subst_selfAdjoint,subst_inst1,subst_entry]
  have a := h.allOpen.wk.impE hj
  unfold Syn.shift at a
  exact (congrAp2 remF (double _ _ _ _ _ _ _ _ (axis_at s (le_trans hj hd))) (.eqRefl _)).eqTrans
    (rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _) a)

theorem of_inverse (A : System) (V : PTm 2) (m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hd : Γ ⊢[PRAAx] le m (inst1 A.d x))
    (s : Γ ⊢[PRAAx] selfAdjoint A.T (inst1 A.d x) (inst1 A.f x) (inst1 A.z x))
    (h : Γ ⊢[PRAAx] inverse A V m x) :
    Γ ⊢[PRAAx] block A V m x := by
  unfold block
  ipra_enter [hi] with [hq,hd,s] using [subst_selfAdjoint,subst_inst1,subst_row,System.subst_size]
  have a := h.allOpen.wk.impE hi
  exact .andI a.andE₁ (of_dual A V _ _ _ hq hd s a.andE₂)

end Doubled

#print axioms Doubled.of_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
