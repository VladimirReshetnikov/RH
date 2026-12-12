import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackPair

/-! A modular Bézout step valid for arbitrary natural
arguments. Choosing the sign by testing the first identity
also works when both arguments vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open PowerResidue (bC bS bT)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

namespace BezoutWord

def first (q a b : PTm n) := sel (bC a b) (bS a b) (pred q*bS a b)
def second (q a b : PTm n) := sel (bC a b) (pred q*bT a b) (bT a b)

theorem subst_gcd {r : ℕ} (σ : Fin n → PTm r) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd,subst_ex2,ConciseIPRA.PTm.subst_succ]

theorem subst_first {r : ℕ} (σ : Fin n → PTm r) (q a b : PTm n) :
    Syn.subst σ (first q a b) = first (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [first,sel,bC,bS,bT,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_pred,
    subst_eqb,subst_gcd,Bezout.subst_cur,PTm.subst_succ,PTm.subst_zero]

theorem subst_second {r : ℕ} (σ : Fin n → PTm r) (q a b : PTm n) :
    Syn.subst σ (second q a b) = second (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [second,sel,bC,bS,bT,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_pred,
    subst_eqb,subst_gcd,Bezout.subst_cur,PTm.subst_succ,PTm.subst_zero]


private theorem oriented {q a b s t g : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] g+t*b ≐ s*a) :
    Γ ⊢[PRAAx] rem (s*a+pred q*t*b) q ≐ rem g q := by
  have p := Common.pos_of_two_le hq
  refine (congrAp2 remF (show Γ ⊢[PRAAx] s*a+pred q*t*b ≐ g+q*(t*b) from ?_) (.eqRefl _)).eqTrans
    (rem_add_mul' p)
  ipra_rw [e.eqSymm,p,pred_succ]
  ipra_ring

theorem combine_gcd (q a b : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (first q a b*a+second q a b*b) q ≐ rem (gcd a b) q := by
  unfold first second
  ipra_rcases eq_or_ne (gcd a b+bT a b*b) (bS a b*a) as e | e with [hq]
  · have s : _ ⊢[PRAAx] bC a b ≐ one := eqb_of_eq e
    exact (congrAp2 remF (congrAdd (congrMul (sel_one s) (.eqRefl _))
      (congrMul (sel_one s) (.eqRefl _))) (.eqRefl _)).eqTrans (oriented hq e)
  · have s : _ ⊢[PRAAx] bC a b ≐ zero := eqb_of_ne e
    have h : _ ⊢[PRAAx] gcd a b+bS a b*a ≐ bT a b*b :=
      .orE (bezout_at a b) (.botE _ (e.wk.impE Prf.hyp0)) Prf.hyp0
    exact (congrAp2 remF ((congrAdd (congrMul (sel_zero s) (.eqRefl _))
      (congrMul (sel_zero s) (.eqRefl _))).eqTrans (add_comm _ _)) (.eqRefl _)).eqTrans
      (oriented hq h)

end BezoutWord

end Stack

end Cofactor

#print axioms Cofactor.Stack.BezoutWord.combine_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
