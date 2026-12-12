import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAdjugateProbe

/-! Read the polar factor at conductor three, and use
doubled rank for all larger conductors. The same determinant
test and probe program work in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

def span (A : System) : PTm 1 := two*width A.f

def admissible (A : System) (C : PTm 3) (x : PTm n) :=
  good A C (inst1 (span A) x) x

ipra_subst admissible [subst_good]

theorem span_at (A : System) (x : PTm n) :
    inst1 (span A) x = two*width (inst1 A.f x) := by
  simp only [span,inst1,two,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_width]

theorem triple (q a : PTm n) (e : Γ ⊢[PRAAx] q ≐ num 3) :
    Γ ⊢[PRAAx] rem (two*(factor q*a)) q ≐ rem a q := by
  have u : Γ ⊢[PRAAx] factor q ≐ two := sel_one (eqb_of_eq e)
  ipra_rw [u,e]
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_mul' (q := a) (.eqRefl two.succ))
  ipra_ring

theorem at_three (A : System) (V : PTm 2) (x : PTm n)
    (hq : Γ ⊢[PRAAx] inst1 A.q x ≐ num 3)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (s : Γ ⊢[PRAAx] Doubled.selfAdjoint A.T (inst1 A.d x) (inst1 A.f x) (inst1 A.z x))
    (g : Γ ⊢[PRAAx] responses A V (two*width (inst1 A.f x)) x) :
    Γ ⊢[PRAAx] block A V x := by
  have p : Γ ⊢[PRAAx] le two (inst1 A.q x) := le_congr (.eqRefl _) hq.eqSymm (by ipra_le!)
  unfold block
  ipra_enter [hi] with [p,hq,dim,s,g] using [subst_width,subst_inst1,subst_probe,System.subst_size,
    Doubled.subst_selfAdjoint,subst_responses]
  have h := read_row g (le_trans hi (by ipra_le!))
  have a := h.andE₂
  refine .andI h.andE₁ ?_
  unfold Rank.probe
  ipra_enter [hj] with [p,hq,dim,s,a] using [subst_width,subst_inst1,Complement.subst_effect,
    Doubled.subst_selfAdjoint,subst_reply]
  have u := read_reply a (le_trans hj (by ipra_le!))
  have m := Doubled.axis_at s (le_trans hj (le_trans (by ipra_le!) dim))
  exact (congrAp2 remF (Doubled.double _ _ _ _ _ _ _ _ m) (.eqRefl _)).eqTrans
    ((rem_mul_congr (Common.pos_of_two_le p) (.eqRefl _) u).eqTrans (triple _ _ hq))

theorem alternative (A : System) (V : PTm 2) (H : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] lt two (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (s : Γ ⊢[PRAAx] Doubled.selfAdjoint A.T (inst1 A.d x) (inst1 A.f x) (inst1 A.z x))
    (g : Γ ⊢[PRAAx] responses A V (two*width (inst1 A.f x)) x) :
    Γ ⊢[PRAAx] Family.alternative A V H x := by
  ipra_rcases lt_or_eq_of_le hq as u | e with [dim,s,g]
  · have v : _ ⊢[PRAAx] le (two*two) (inst1 A.q x) := le_trans (by ipra_le!) u
    have t := ordinary A V _ _ v g
    exact .orI₂ (.orI₁ (.andI v (Doubled.of_inverse _ _ _ _ (le_trans (by ipra_le!) v) dim s t)))
  · exact .orI₁ (at_three A V _ e.eqSymm dim s g)

theorem certified (A : System) (C : PTm 3) (H : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] lt two (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (s : Γ ⊢[PRAAx] Doubled.selfAdjoint A.T (inst1 A.d x) (inst1 A.f x) (inst1 A.z x))
    (g : Γ ⊢[PRAAx] admissible A C x) :
    Γ ⊢[PRAAx] Family.alternative A (probe A C (span A)) H x := by
  have u := computed A C (span A) x (by ipra_le! with [hq]) (by rw [span_at]; exact dim) g
  rw [span_at] at u
  exact alternative _ _ _ _ hq dim s u

#print axioms certified

end Cofactor

#print axioms Cofactor.alternative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
