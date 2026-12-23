import IPRADerivations.Foundations.SignedFloorQuotient
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBalancedRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadic

/-! # A single dyadic rounding for a sum of local errors

Allow independent multiplicities for an integer valuation and the
dyadic remainder. Round only after summing the latter. The weighted
cost is uniform in the prime cutoff and in the harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedFloor (zle_quo_of_mul_le)
open FactorVector (digits_bound)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column column_reads)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {n : ℕ} {Δ : List (Fm PTm n)} {Γ : List (Fm PTm 1)}

def pooledRow (G h Z A C : PTm 1) :=
  combine (dyadicRow (h*C)) (valuationRow G) (h*Z*A)

theorem pooled_at (G h Z A C : PTm 1) (p x : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((pooledRow G h Z A C).val p x)
      (ZT.ofNat (scalarAt (h*Z*A) x*val p (scalarAt G x)+quo (scalarAt (h*C) x) (pw two p))) := by
  have eq := combine_at (Δ := Δ) (dyadicRow (h*C)) (valuationRow G) (h*Z*A) p x
  rw [dyadic_at,valuation_at] at eq
  ipra_lc [pooledRow] ZT.toZ_eq eq

theorem pooled_floor (G h Z A C : PTm 1) (p x : PTm n) {a : ZT n}
    (paid : Δ ⊢[PRAAx] zle
      (ZT.ofNat (pw two p)*(a-ZT.ofNat (scalarAt (h*Z*A) x*val p (scalarAt G x))))
      (ZT.ofNat (scalarAt (h*C) x))) :
    Δ ⊢[PRAAx] zle a ((pooledRow G h Z A C).val p x) := by
  have hd := pw_one_le (Γ := Δ) Common.one_le_two p
  ipra_zle zsl (zle_quo_of_mul_le hd paid) with ZT.toZ_eq (pooled_at G h Z A C p x)

variable {s : Scale} {M L G J : PTm 1}

theorem pooled_total (h Z A C : PTm 1) (hw : s.w = column M L) (hf : s.F = fact L)
    (hg : Γ ⊢[PRAAx] le one G) (cap : Γ ⊢[PRAAx] le G (pw two J)) :
    Γ ⊢[PRAAx] zle (total s (pooledRow G h Z A C)) (ZT.ofNat (h*s.F*(two*Z*A*J+two*C))) := by
  have logs := column_reads (Γ := Γ) M L s.N (var 0)
  rw [at_variable,at_variable,← hw] at logs
  have mass := weighted_valuation G s.w s.N (var 0) M L logs
  have rem := dyadic_sum (h*C) s.w s.N (var 0) M L logs
  rw [at_variable,← hf] at mass rem
  have bits := digits_bound s.N G J hg cap
  have eq := total_combine (Γ := Γ) s (dyadicRow (h*C)) (valuationRow G) (h*Z*A)
  unfold pooledRow
  unfold total at eq ⊢
  ipra_zle [two] zsl rem + sl (zero_le (two*succ s.N*quo (h*C) (pw two s.N)*s.F)) +
    𝔞 (h*Z*A)*(zsl mass + 𝔞 s.F*sl bits) with -ZT.toZ_eq eq

/-- A reserve of q real units pays for an extra finite row without
changing the other row, its multiplicity or the comparison price. -/
theorem balanced_add_total {a b H : ZT 1} {R E B : ZB} {v : PTm 1} (q : PTm 1)
    (paid : Γ ⊢[PRAAx] balancedBudget s a R B v H)
    (fee : Γ ⊢[PRAAx] zle (total s E) (ZT.ofNat (s.c*s.F*q)))
    (room : Γ ⊢[PRAAx] zle (b+ZT.ofNat (s.K*q)) a) :
    Γ ⊢[PRAAx] balancedBudget s b (combine R E one) B v H := by
  unfold balancedBudget at paid ⊢
  ipra_zle zsl paid + 𝔞 (s.K*s.U)*zsl fee + 𝔞 (s.U*s.F*s.c)*zsl room with
    -𝔞 (s.K*s.U)*ZT.toZ_eq (total_combine s R E one)

#print axioms pooled_at
#print axioms pooled_floor
#print axioms pooled_total
#print axioms balanced_add_total

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
