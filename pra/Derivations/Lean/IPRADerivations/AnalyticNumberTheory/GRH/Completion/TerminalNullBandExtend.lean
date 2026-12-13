import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandPrefix

/-! Append one spaced factor. The low coefficients survive at the chosen digit multiplied by the selected coefficient of the new factor, and the enlarged prefix is ready for the next site. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extendsBand (p F S H W M A B j i : PTm n) :=
  let V := liftMul p F S H A B
  let q := pw p (succ H)
  withinBand q F M V ⋏ entry V (W*j+i) ≐ rem (entry B (W*j) * entry A i) q
ipra_subst extendsBand

theorem extend_band (w f : PTm 2) (p F S H W L A B x M j i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (room : Γ ⊢[PRAAx] le (W*L) M) (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j L)
    (low : Γ ⊢[PRAAx] withinBand (pw p (succ H)) F W A)
    (eq : Γ ⊢[PRAAx] B ≐ weightedVector w f (pw p (succ H)) F L x)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) :
    Γ ⊢[PRAAx] extendsBand p F S H W M A B j i := by
  let q := pw p (succ H)
  have hw := le_trans (Common.one_le_succ _) hi
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have pos := Common.pos_of_one_le hq
  have hF := le_trans (Common.one_le_succ _) (lt_of_lt_of_le (band_lt W L j i hj hi) fit)
  have joined := (product_congr _ _ _ low eq).eqTrans (join_product w f p F S H W L A x hp hF fit hf)
  have read := (entry_congr eq (.eqRefl _)).eqTrans (spaced_read w f q F W L x j hw fit hf hj)
  unfold extendsBand
  refine .andI ?_ ?_
  · ipra_rw [joined] using [subst_withinBand]
    exact join_prefix w q F W L A x M hq room
  · refine (entry_congr joined (.eqRefl _)).eqTrans ((join_at w q F W L A x j i fit hj hi).eqTrans ?_)
    exact rem_mul_congr pos
      ((rem_rem' _ pos).eqSymm.eqTrans (congrAp2 remF read.eqSymm (.eqRefl _))) (rem_rem' _ pos)

#print axioms extend_band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
