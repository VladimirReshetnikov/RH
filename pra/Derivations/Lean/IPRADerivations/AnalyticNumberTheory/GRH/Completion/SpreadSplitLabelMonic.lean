import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelBound

/-! Strip the leading coefficient of a monic polynomial
of degree N. A product below p^N gets an out-of-range code,
so every match with a coefficient word is an exact equality
of full polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def choose (i j a b : PTm n) := leBit i j*a+monus one (leBit i j)*b
def strip (B u : PTm n) := choose B u (monus u B) B

ipra_subst choose [leBit]
ipra_subst strip

theorem yes {i j : PTm n} (a b : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] choose i j a b ≐ a := by
  unfold choose
  have e : Γ ⊢[PRAAx] monus one one ≐ zero := le_refl one
  ipra_rw [leBit_of_le h,e]
  ipra_ring

theorem no {i j : PTm n} (a b : PTm n) (h : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] choose i j a b ≐ b := by
  unfold choose
  ipra_rw [leBit_of_lt h,monus_zero]
  ipra_ring

theorem encode (p N x w : PTm n) (e : Γ ⊢[PRAAx] x ≐ fullWord p N w) :
    Γ ⊢[PRAAx] strip (pw p N) x ≐ w := by
  have u : Γ ⊢[PRAAx] x ≐ w+pw p N := e.eqTrans (congrAdd (.eqRefl _) (one_mul _))
  have b := le_congr (.eqRefl _) u.eqSymm (le_add_left _ _)
  exact (yes _ _ b).eqTrans ((congrMonus u (.eqRefl _)).eqTrans (add_monus _ _))

theorem decode (p N x w : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw p N))
    (e : Γ ⊢[PRAAx] strip (pw p N) x ≐ w) :
    Γ ⊢[PRAAx] x ≐ fullWord p N w := by
  ipra_cases (lt_or_le x (pw p N)) as [small,big] with [hw,e]
  · have q := e.eqSymm.eqTrans (no _ _ small)
    exact lt_irrefl _ _ (lt_congr q (.eqRefl _) hw)
  · have q := (yes _ _ big).eqSymm.eqTrans e
    exact (eq_add_of_le big).eqTrans ((add_comm _ _).eqTrans (congrAdd q (one_mul _).eqSymm))

#print axioms encode
#print axioms decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
