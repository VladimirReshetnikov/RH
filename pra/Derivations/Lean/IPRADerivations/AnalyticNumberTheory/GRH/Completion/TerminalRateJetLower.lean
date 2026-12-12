import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms

/-! The price of a longer jet dominates the combined prices of two
shorter jets. In the original diagrams the initial columns already
cover the full weight at every row below the initial rank. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetLower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalCofactorMinorBounds (factorial_mono)
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchLevelReadback (log_mono)
open TerminalGainArchLiftDiagrams (size initialColumns)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchScaledJet (jet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial (a w : PTm n) : Γ ⊢[PRAAx] le (fact a*fact w) (fact (a+w)) := by
  ipra_induct_upto w (by trivial) using [fact]
  · exact le_congr ((congrMul (.eqRefl _) (fact_zero zero)).eqTrans
      (Common.mul_one_right (fact a))).eqSymm (congrAp2 factF (add_zero a).eqSymm (.eqRefl _)) (le_refl _)
  · ipra_step [ih,_hi]
    ipra_scope i sh Δ shifting [a]
    have next : Δ ⊢[PRAAx] le (succ i) (succ (a'+i)) := by ipra_le!
    have left : Δ ⊢[PRAAx] fact a'*fact (succ i) ≐ fact a'*fact i*succ i :=
      (congrMul (.eqRefl _) (fact_succ _ _)).eqTrans (mul_assoc _ _ _).eqSymm
    have right : Δ ⊢[PRAAx] fact (a'+succ i) ≐ fact (a'+i)*succ (a'+i) :=
      (congrAp2 factF (add_succ _ _) (.eqRefl _)).eqTrans (fact_succ _ _)
    exact le_congr left.eqSymm right.eqSymm (Common.mul_le_mul ih next)

theorem mono (M L E V a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (jet M L E V a) (jet M L E V b) :=
  add_le_add₂ (mul_le_mul_left E (log_mono M _ (fact a) (fact b)
    (OrderTactics.factF_one_le _ _) (factorial_mono a b h))) (mul_le_mul_right V h)

theorem combined (M L E V a w l : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M*(fact a*fact w)) L)
    (len : Γ ⊢[PRAAx] le (a+w) l) :
    Γ ⊢[PRAAx] le (jet M L E V a+jet M L E V w) (jet M L E V l) := by
  have add : Γ ⊢[PRAAx] le (logNum M (fact L) (fact a)+logNum M (fact L) (fact w))
      (logNum M (fact L) (fact a*fact w)) :=
    (harmonic_log_numerator_mul_bounds hM (OrderTactics.factF_one_le _ _)
      (OrderTactics.factF_one_le _ _) paid).andE₁
  have log := le_trans add (log_mono M (fact L) (fact a*fact w) (fact l)
    (OrderTactics.factF_one_le _ _) (le_trans (factorial a w) (factorial_mono _ _ len)))
  ipra_le! with [mul_le_mul_left E log,mul_le_mul_right V len] using [jet]

private theorem initial (k r w : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r)
    (hk : Γ ⊢[PRAAx] le k (succ r)) :
    Γ ⊢[PRAAx] le w (initialColumns k r w) := by
  have cubic : Γ ⊢[PRAAx] le (num 4*r) (pw r (num 8)) :=
    le_trans (le_congr (.eqRefl _) (Common.pw_two r).eqSymm (mul_le_mul_right r hr))
      (pw_le_pw_exp (le_trans (by ipra_le!) hr) (by ipra_le!))
  let N := finalRank k one r
  have cap : Γ ⊢[PRAAx] le (quo N two) (num 3*pw r (num 8)) := by
    have q : Γ ⊢[PRAAx] le (two*quo N two) N := Division.mul_quo_le (Common.succ_pos one)
    ipra_le! with [q,hk,hr,cubic] using [N,finalRank]
  have sub : Γ ⊢[PRAAx] le (quo N two) (w+num 3*pw r (num 8)) := le_trans cap (le_add_left _ _)
  ipra_le! with [eq_add_of_le sub,cap] using [N,initialColumns]

theorem covered (k r a w j i : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (hk : Γ ⊢[PRAAx] le k (succ r))
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] le (eqb i zero*a+w) (size k r a w j i) := by
  have wt := le_congr (.eqRefl _) (one_mul _).eqSymm (initial k r w hr hk)
  have row := le_congr (.eqRefl _) (congrMul ((lt_bit_one_iff i k).iffMpr hi).eqSymm
    (.eqRefl (initialColumns k r w))) wt
  exact le_trans (add_le_add_left _ row) (le_add_right _ _)

#print axioms combined
#print axioms covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetLower
