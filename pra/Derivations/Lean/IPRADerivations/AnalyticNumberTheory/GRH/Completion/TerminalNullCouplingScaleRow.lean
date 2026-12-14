import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalePlan

/-! Prove linearity of every source row under a common modular change of the scalar list. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

private theorem scale_entry (q w c x r : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (w * rem (c*x) q * r) q ≐ rem (c * (w*x*r)) q := by
  have pos := Common.pos_of_one_le hq
  refine (rem_mul_congr pos (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)) (.eqRefl _)).eqTrans ?_
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

variable (s : SourcePlan) (a : FamilyNetwork 1)

theorem scale_row {Δ : List (Fm PTm 1)} (b D d j c : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) :
    Δ ⊢[PRAAx] rem ((s.scale a.p d c).rowSum a b D d j) (pw a.p d) ≐
      rem (c * s.rowSum a b D d j) (pw a.p d) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) d
  refine rem_sum_factor _ _ _ _ _ _ _ pos ?_
  ipra_enter [_ht] with [pos] using [subst_pairT,pw]
  rw [← row_body_at,← row_body_at]
  refine (congrAp2 remF (row_entry _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (congrAp2 remF (congrMul (.eqRefl _) (row_entry _ _ _ _).eqSymm) (.eqRefl _)))
  have index (f : PTm 2) : inst2 f (var 0 : PTm 2) (var 1) = f := by
    simpa only [Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using source_index f
  rw [matrix_at,matrix_at,index,index]
  exact scale_entry _ _ _ _ _ pos

end SourcePlan

#print axioms SourcePlan.scale_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
