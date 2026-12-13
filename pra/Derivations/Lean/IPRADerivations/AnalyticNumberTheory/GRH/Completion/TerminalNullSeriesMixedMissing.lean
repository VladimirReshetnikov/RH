import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedAbsent

/-! Eliminate the early degrees and absent partner degrees from
the residual divisibility condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialProductGaussianEmbedding (contribution_inside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside)
open TerminalJetExponential (starts_one starts_at power_starts multiply_zero_left multiply_zero_right)
open GaussianRationalFubini (column_body_at column_entry)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem early_cell (p e N X Y h k d i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i h)
    (hk : Γ ⊢[PRAAx] le k N) (hd : Γ ⊢[PRAAx] le d k)
    (hx : Γ ⊢[PRAAx] noConstants X h) (low : Γ ⊢[PRAAx] lt d (pw p e)) :
    Γ ⊢[PRAAx] degreeCell p e N X Y k i d ≐ scalarZero := by
  have hq := Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp.andE₁) e)
  have bound := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right N hq)
  have a := power_starts (entry X i) N one (pw p e) (starts_one _ _ (no_constants_at _ _ _ hx hi))
  have z := starts_at _ _ _ d a (Common.lt_succ_of_le (le_trans hd (le_trans hk bound)))
    (lt_congr (.eqRefl _) (Common.mul_one_right _).eqSymm low)
  exact (contribution_inside _ _ _ _ _ hd).eqTrans
    ((RationalAlgebra.multiply_congr z (.eqRefl _)).eqTrans (multiply_zero_left _))

theorem missing_column (p e N X Y h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] noConstants X h)
    (hk : Γ ⊢[PRAAx] le k N) (hd : Γ ⊢[PRAAx] le d k)
    (missing : Γ ⊢[PRAAx] lt d (pw p e) ⋎ absentDegree Y h (monus k d)) :
    Γ ⊢[PRAAx] clears p one (degreeColumn p e N X Y h k d) := by
  refine clears_sum _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp,hx,hk,hd,missing] using [subst_pairT,subst_linkData,Fermat.subst_prime,
    subst_noConstants,subst_absentDegree]
  rw [← column_body_at]
  refine clears_congr ((column_entry _ _ _ _).eqTrans (degree_cell_at _ _ _ _ _ _ _ _))
    (clears_congr ?_ (clears_zero _ _ hp))
  ipra_cases missing as [low,a] with [hp,hx,hk,hd,hi]
  · exact early_cell _ _ _ _ _ _ _ _ _ hp hi hk hd hx low
  exact absent_cell _ _ _ _ _ _ _ _ _ hi hk hd a

#print axioms early_cell
#print axioms missing_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
