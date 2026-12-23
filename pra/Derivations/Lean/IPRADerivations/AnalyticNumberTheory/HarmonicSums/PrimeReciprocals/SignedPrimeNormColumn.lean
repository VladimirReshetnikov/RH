import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeNormRow
import IPRADerivations.Foundations.SignedColumnEntry

/-! # A single column for the total cost of a multiplier

Store the aggregate at the first embedding. Summing a positive number
of entries recovers the prescribed valuation with its sign and scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_shift)
open PolynomialBisection (zle_congr zle_refl)
open RationalPrimeValuation (value)

def normColumn (B : ZB) (q d : PTm 1) :=
  Foundations.SignedColumnEntry.column (normRow B q d) one

theorem normColumn_at {n : ℕ} {Γ : List (Fm PTm n)}
    (B : ZB) (q d m : PTm 1) (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt m x)) :
    Γ ⊢[PRAAx] ZT.eq ((fees (normColumn B q d) one m).val p x)
      (B.val p x + ZT.ofNat (scalarAt d x)*value p (scalarAt q x)) := by
  have unit : scalarAt one x = one := by simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  apply ZT.derive
  unfold normColumn
  rw [ZT.toZ_eq (Foundations.SignedColumnEntry.total _ _ _ _ _ hm),ZT.toZ_mul,unit,
    ZT.toZ_eq (normRow_at B q d p x)]
  simp [ZT.toZ_ofNat]

theorem normColumn_bounds {Γ : List (Fm PTm 1)} (B : ZB) (q d m N : PTm 1)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] localBounds (fees (normColumn B q d) one m) B q d N (var 0) := by
  unfold localBounds
  ipra_enter [_hi,_hp] with [hm]
  ipra_scope i sh Δ
  have pos : Δ ⊢[PRAAx] le one (scalarAt m (var 1)) := by rw [at_shift]; exact hm
  have read := normColumn_at B q d m (var 0) (var 1) pos
  simp only [at_shift] at read
  exact zle_congr rfl (ZT.toZ_eq read) (zle_refl _)

#print axioms normColumn_at
#print axioms normColumn_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
