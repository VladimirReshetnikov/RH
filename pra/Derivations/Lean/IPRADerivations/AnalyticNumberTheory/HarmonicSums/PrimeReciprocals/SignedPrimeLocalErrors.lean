import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePooledFees

/-! # Bounding the total charge for local valuation and rounding errors -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

/-- Data determining the two error bounds before the prime is known. -/
structure LocalErrors where
  order : PTm 1
  copies : PTm 1
  exponent : PTm 1
  remainder : PTm 1

namespace LocalErrors

variable (d : LocalErrors)

def fee (h : PTm 1) := pooledRow d.order h d.copies d.exponent d.remainder

def fits (J v N : PTm 1) :=
  le one d.order ⋏ le d.order (pw two J) ⋏
    le (two*d.copies*d.exponent*J+two*d.remainder) (v*N)

theorem total_le (S : Scale) (M L J v N : PTm 1) (hw : S.w = column M L) (hf : S.F = fact L)
    (bounds : Γ ⊢[PRAAx] d.fits J v N) :
    Γ ⊢[PRAAx] zle (total S (d.fee S.c)) (ZT.ofNat (S.c*S.F*(v*N))) := by
  have cost := pooled_total (s := S) S.c d.copies d.exponent d.remainder hw hf bounds.andE₁ bounds.andE₂.andE₁
  ipra_zle [fee] zsl cost + 𝔞 (S.c*S.F)*sl bounds.andE₂.andE₂

end LocalErrors

#print axioms LocalErrors.total_le

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
