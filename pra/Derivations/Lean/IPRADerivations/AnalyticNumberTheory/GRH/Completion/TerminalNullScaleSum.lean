import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullScaleWeight

/-! The whole tuple sum acquires a scalar p when the exponent in its
weights increases by one. No pivot or nonvanishing test is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open HeckeColengthResidueSums (coordinateBody weighted_vector_at)
open TerminalJetResidueProducts (rem_sum_factor scaledCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tuple_sum_shift_at (p F S H Q R T L u l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    let V := fun t => tupleSum p F S H Q (rowWeights p H t R L) T L
    Γ ⊢[PRAAx] entry (V (succ u)) l ≐ rem (p * entry (V u) l) (pw p (succ H)) := by
  intro V
  let q := pw p (succ H)
  let f := coordinateBody tupleWeight tupleBody
  let x := fun t => tupleData p F S H Q (rowWeights p H t R L) T
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have pos := Common.pos_of_one_le hq
  have read (t : PTm n) := weighted_vector_at tupleWeight tupleBody q F L (x t) l hl
  refine (read (succ u)).eqTrans (Prf.eqTrans ?_
    (rem_mul_congr pos (.eqRefl (rem p q)) (rem_eq_of_eq_rem pos (read u)).eqSymm))
  refine rem_sum_factor f f L q p (pairT (x (succ u)) l) (pairT (x u) l) hq ?_
  dsimp only [x,q]
  ipra_enter [hw] with [hp] using [Fermat.subst_prime,subst_tupleData,subst_rowWeights]
  exact tuple_summand_shift _ _ _ _ _ _ _ _ _ _ _ hp hw

theorem tuple_sum_shift (p F S H Q R T L u : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let V := fun t => tupleSum p F S H Q (rowWeights p H t R L) T L
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F p (V u) (V (succ u)) := by
  intro V
  unfold scaledCoordinates
  dsimp only [V]
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_tupleSum,subst_rowWeights]
  exact tuple_sum_shift_at _ _ _ _ _ _ _ _ _ _ hp hl

#print axioms tuple_sum_shift_at
#print axioms tuple_sum_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
