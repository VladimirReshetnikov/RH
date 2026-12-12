import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussHalfRead

/-! Inject the polar radical into q^(d−w) codes from a 2I
minor of width 2w. For a symmetric quadratic matrix at an even
conductor this tests twice a unit matrix, avoiding the impossible
unit condition on its polar matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed_lt)
open SourceCoefficientReductionRadix (eq_of_digits)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

theorem digit_equal (A : System) (V : PTm 2) (h k i x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (g : Γ ⊢[PRAAx] block A V (two*width (inst1 A.f x)) x)
    (rh : Γ ⊢[PRAAx] A.radical h x) (rk : Γ ⊢[PRAAx] A.radical k x)
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 A.d x)) :
    Γ ⊢[PRAAx] digit (inst1 A.q x) h i ≐ digit (inst1 A.q x) k i := by
  have p : Γ ⊢[PRAAx] le two (inst1 A.q x) := by ipra_le! with [hq]
  ipra_rcases lt_or_le i (two*width (inst1 A.f x)) as u | v with [hq,dim,g,rh,rk,e,hi,p]
  · have a := initial A _ _ _ _ hq dim e u
    have b := times_two A V _ _ _ _ _ p dim u g rh rk (terminal A _ _ _ hq e)
    have t := Common.pos_of_two_le p
    exact mul_eq_cancel_at (.eqRefl one.succ) ((div_mod_at t).andE₁.eqTrans
      ((congrAdd (congrMul (.eqRefl _) a) b).eqTrans (div_mod_at t).andE₁.eqSymm))
  · exact unchanged A _ _ _ _ hq e hi v

theorem injective (A : System) (V : PTm 2) (h k x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (g : Γ ⊢[PRAAx] block A V (two*width (inst1 A.f x)) x)
    (hh : Γ ⊢[PRAAx] lt h (A.size x)) (hk : Γ ⊢[PRAAx] lt k (A.size x))
    (rh : Γ ⊢[PRAAx] A.radical h x) (rk : Γ ⊢[PRAAx] A.radical k x)
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x) :
    Γ ⊢[PRAAx] h ≐ k := by
  refine eq_of_digits (inst1 A.q x) (inst1 A.d x) _ _ (by ipra_le! with [hq]) hh hk ?_
  have d : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (inst1 A.d x)) ⟶
      digit (Syn.shift (inst1 A.q x)) (Syn.shift h) (var 0) ≐
        digit (Syn.shift (inst1 A.q x)) (Syn.shift k) (var 0)) := by
    ipra_enter [hi] with [hq,dim,g,rh,rk,e] using [subst_digit,subst_inst1,System.subst_radical,
      subst_width,subst_block]
    exact digit_equal A V _ _ _ _ hq dim g rh rk e hi
  exact d.allOpen.wk.impE Prf.hyp0

theorem separates (A : System) (V : PTm 2) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (g : Γ ⊢[PRAAx] block A V (two*width (inst1 A.f x)) x) :
    Γ ⊢[PRAAx] A.separates (code A) (pw (inst1 A.q x) (inst1 (tail A) x)) x := by
  unfold System.separates
  ipra_enter [hh,rh] with [hq,dim,g] using [System.subst_size,System.subst_radical,System.subst_unique,
    subst_inst1,subst_width,subst_block]
  refine .andI ?_ ?_
  · rw [code_at]
    exact packed_lt _ _ _ _ (valid _ _ _ hq)
  unfold System.unique
  ipra_enter [hk,rk,e] with [hh,rh,hq,dim,g] using [System.subst_size,System.subst_radical,
    subst_inst1,subst_width,subst_block]
  exact injective A V _ _ _ hq dim g hk hh rk rh e

#print axioms injective

end Doubled

#print axioms Doubled.separates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
