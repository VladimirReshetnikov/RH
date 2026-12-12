import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassCount

/-! In the proof of the bound for the sum of row sizes, each lift
separately admits the same main term plus slack. Thus we can bound
the product using a single rational rate U/V. The actual matrix
dimensions, growth rates and residuals can still vary with the step.
Only the cross-multiplied integer comparison is used for induction. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open TerminalLiftProduct (upper lower upper_step lower_step)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def slopes (x k U V : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    le (inst2 s.num (var 0) (Syn.shift x)*Syn.shift V)
      (Syn.shift U*inst2 s.den (var 0) (Syn.shift x)))

def comparison (I H x k U V : PTm n) :=
  le (upper s.num I k x*(H*pw V k)) (I*pw (PTm.num 4*U) k*lower s.den H k x)

ipra_subst slopes [Syn.subst_shift,Syn.shift_subst]
ipra_subst comparison

theorem extend (I H x k U V : PTm n)
    (h : Γ ⊢[PRAAx] s.comparison I H x k U V)
    (g : Γ ⊢[PRAAx] le (inst2 s.num k x*V) (U*inst2 s.den k x)) :
    Γ ⊢[PRAAx] s.comparison I H x (succ k) U V := by
  unfold comparison at *
  ipra_rw [upper_step s.num I k x,lower_step s.den H k x,pw_succ V k,pw_succ (PTm.num 4*U) k]
  exact le_congr (by ipra_ring) (by ipra_ring)
    (Common.mul_le_mul h (mul_le_mul_left (PTm.num 4) g))

theorem product_bound (I H x k U V : PTm n) (a : Γ ⊢[PRAAx] s.slopes x k U V) :
    Γ ⊢[PRAAx] s.comparison I H x k U V := by
  ipra_induct_upto k (le_QF _ _) using [subst_comparison]
  · unfold comparison upper lower LeanProofs.IPRA.Foundations.MixedRadix.Pl
    ipra_rw [prod_zero (PTm.num 4*s.num) x,prod_zero s.den x,pw_zero V,pw_zero (PTm.num 4*U)]
    exact le_refl _
  · ipra_step [ih,hj] with [a] using [subst_comparison]
    ipra_specialize a at (var 0) as g with [hj] using [slopes]
    exact s.extend _ _ _ _ _ _ ih g

#print axioms extend
#print axioms product_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
