import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMargins
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleGramPrice

/-! An a priori bound for the selected Gram determinant which is independent of the greedy rank. The same exponent works on both sides of the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_represents)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (order_of_representations)
open SpreadColumnBasis.Short (scalar_upper)
open TerminalHadamardScalar (rational_power_representation)
open TerminalRowGramDiagonal (weighted_gram_diagonal_value subst_diagonalValue)
open TerminalRowGramHadamard (weighted_gram_hadamard)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded weighted_gram_entry_bound unit_weights_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramSize (b H k : PTm n) := pw (succ (b*(H*H))) k

theorem columns_of_radius (A b k r H : PTm n) (hr : Γ ⊢[PRAAx] le r k)
    (e : Γ ⊢[PRAAx] entriesBounded A b k H) :
    Γ ⊢[PRAAx] columnCaps one A b r zero (natCode (b*(H*H))) := by
  unfold columnCaps
  ipra_enter [hi] with [hr,e] using [subst_entriesBounded,subst_diagonalValue]
  ipra_scope i sh Δ shifting [A,b,k,H]
  have hik := le_trans hi hr
  have a := weighted_gram_entry_bound one A' b' k' zero H' one i i e (unit_weights_bounded _ _) hik hik
  exact scalar_upper _ _ (bound_congr (weighted_gram_diagonal_value one A' b' k' zero i hik)
    (congrMul (.eqRefl _) (one_mul _)) (.eqRefl _) a)

theorem gram_of_columns (A b r U : PTm n)
    (caps : Γ ⊢[PRAAx] columnCaps one A b r zero (natCode U)) :
    Γ ⊢[PRAAx] rationalLE (determinantValue one A b r zero) (natCode (pw U r)) := by
  refine transitive (weighted_gram_hadamard one A b r zero (natCode U) caps) ?_
  have h := rational_power_representation (natCode U) U one r (natCode_represents (Γ := Γ) U)
  ipra_rw [Order.pw_one_base r] at h
  exact order_of_representations _ _ (ZT.ofNat (pw U r)) (ZT.ofNat (pw U r)) one one h (natCode_represents _) (le_refl _) (le_refl _)
    (by ipra_zle sl (le_refl r))

theorem gram_of_radius (A b k r H : PTm n) (hr : Γ ⊢[PRAAx] le r k)
    (e : Γ ⊢[PRAAx] entriesBounded A b k H) :
    Γ ⊢[PRAAx] rationalLE (determinantValue one A b r zero) (natCode (gramSize b H k)) :=
  transitive (gram_of_columns _ _ _ _ (columns_of_radius A b k r H hr e))
    (natCode_order _ _ (le_trans (pw_le_pw r (le_succ_self _)) (pw_le_pw_exp (Common.one_le_succ _) hr)))

#print axioms columns_of_radius
#print axioms gram_of_columns
#print axioms gram_of_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
