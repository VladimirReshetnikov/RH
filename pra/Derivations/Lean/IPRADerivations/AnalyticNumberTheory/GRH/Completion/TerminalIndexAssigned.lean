import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTable

/-! The explicit index program fits the prime allowance on every row.
The number of copies in the summed fee is exactly the degree times
the local power, including when a prime has repeated embeddings. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexTable

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingSource (fees)
open TerminalGainPrice (at_variable)
open TerminalIndexLossScan (cap localCaps)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P T m : PTm 1)

theorem fits (p x : PTm n) (hd : Γ ⊢[PRAAx] le one (scalarAt (scale s) x)) :
    Γ ⊢[PRAAx] cap (fees (table s P T) one m) s.signed.neg (scalarAt (scale s) x)
      (num 9*(scalarAt m x*scalarAt P x)*scalarAt T x) p x := by
  have q : Γ ⊢[PRAAx] le (scalarAt (scale s) x*row s P T p x)
      (num 9*scalarAt P x*scalarAt T x*inst2 s.signed.neg p x) :=
    Division.mul_quo_le (Common.pos_of_one_le hd)
  unfold cap
  refine le_trans ?_ (le_add_left _ _)
  ipra_rw [fee_at s P T m p x]
  ipra_le 𝔞 (scalarAt m x)*sl q

theorem assigned {Δ : List (Fm PTm 1)} (N : PTm 1) (hd : Δ ⊢[PRAAx] le one (scale s)) :
    Δ ⊢[PRAAx] localCaps (fees (table s P T) one m) s.signed.neg
      (scale s) (num 9*(m*P)*T) N (var 0) := by
  have hs : Δ ⊢[PRAAx] le one (scalarAt (scale s) (var 0)) := by
    rw [at_variable]
    exact hd
  suffices h : Δ ⊢[PRAAx] localCaps (fees (table s P T) one m) s.signed.neg
      (scalarAt (scale s) (var 0))
      (num 9*(scalarAt m (var 0)*scalarAt P (var 0))*scalarAt T (var 0)) N (var 0) by
    simpa only [at_variable] using h
  unfold localCaps
  ipra_enter [_hi,_hp] with [hs] using [subst_scalarAt]
  exact fits s P T m _ _ hs

#print axioms fits
#print axioms assigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexTable
