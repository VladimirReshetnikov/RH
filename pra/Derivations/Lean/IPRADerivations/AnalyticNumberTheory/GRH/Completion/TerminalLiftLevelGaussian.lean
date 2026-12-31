import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! # Gaussian factor of the selected level

The certified interval already fixes the selected prime's residue class.
The original modulus contributes the factor four needed for the two-square witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (Aw Bw fermat_witness one_lt_four)
open CrtBijection (rem_small)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (select_interval_spec)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)}

theorem selected_squares (s : Inputs) (X t w J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    let N := level s X t J
    Γ ⊢[PRAAx] Aw N * Aw N + Bw N * Bw N ≐ N := by
  intro N
  let Q := progressionModulus s.leftModulus s.twist X
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus :=
    dvd_of_multiple (k := num 4620) (orig.eqTrans (by ipra_ring))
  have divides : Γ ⊢[PRAAx] dvd (two*two) Q :=
    dvd_trans_all (dvd_mul_all s.twist four) (Common.dvd_pw _ (Common.one_le_mul _ _ Common.one_le_two
      (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _))))
  have row := select_interval_spec Q _ _ cert.andE₂.andE₁
  have res : Γ ⊢[PRAAx] rem N Q ≐ one := row.andE₂.andE₁
  exact fermat_witness (prime_of_test row.andE₁) (.orI₂
    ((rem_rem_of_dvd divides).eqSymm.eqTrans ((rem_of_eq res).eqTrans
      (rem_small (Common.pos_of_two_le one_lt_four) one_lt_four))))

#print axioms selected_squares

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
