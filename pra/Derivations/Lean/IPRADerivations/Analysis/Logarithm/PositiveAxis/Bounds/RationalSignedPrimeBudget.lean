import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrimeProductRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeMajorant
import IPRADerivations.Foundations.GeneratedModels.GeneratedSignedSum
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Summing signed prime prices against natural allowances

Use the upper harmonic weight for the allowance and the lower weight for
the credit. Both weights vanish at nonprime indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GeneratedModels (theory sum_zle_model)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open HarmonicDyadic (harmonicLogNumerator)
open Products (fact)
open Primes (prime)
open Valuation (isP)

def primeLowerWeight (B L : PTm 1) : PTm 2 :=
  isP (var 0) * (Syn.shift B * harmonicLogNumerator (Syn.shift B) (var 0) (fact (Syn.shift L)))

theorem primeLowerWeight_at (B L p : PTm 1) :
    inst2 (primeLowerWeight B L) p (var 0) =
      isP p * (B * harmonicLogNumerator B p (fact L)) := by
  simp only [primeLowerWeight,inst2,↓FactorVector.subst_isP,harmonicLogNumerator,Harmonic.S,
    fact,PTm.subst_mul,PTm.subst_monus,subst_ap2,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,subst_shift_unary]

theorem primeWeight_at (B L p : PTm 1) :
    inst2 (primeWeight B L) p (var 0) = isP p * harmonicUpper p B L := by
  simp only [primeWeight,inst2,↓FactorVector.subst_isP,harmonicUpper,
    Harmonic.S,fact,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,subst_shift_unary]

private def scalePrices (f : ZB) (D : PTm 1) : ZB :=
  let w := ZT.ofNat (Syn.shift D) * (⟨f.pos,f.neg⟩ : ZT 2)
  ⟨w.pos,w.neg⟩

private theorem scalePrices_at (f : ZB) (D p : PTm 1) :
    (scalePrices f D).val p (var 0) = ZT.ofNat D * f.val p (var 0) := by
  change (ZT.ofNat (Syn.shift D) * (⟨f.pos,f.neg⟩ : ZT 2)).subst ![p,var 0] = _
  rw [ZT.subst_mul,ZT.subst_ofNat,subst_shift_unary]
  rfl

private theorem scalePrices_sum {Γ : List (Fm PTm 1)} (f : ZB) (D N : PTm 1) :
    ZT.toZ Γ ((scalePrices f D).sum N (var 0)) =
      ZT.toZ Γ (ZT.ofNat D) * ZT.toZ Γ (f.sum N (var 0)) := by
  refine ZB.toZ_sum_scale _ _ _ _ _ _ (.allI (.impI ?_))
  simp only [ZB.val,inst2_shift_var,ZT.subst_ofNat]
  exact ZT.derive rfl

private theorem nat_at (F : PTm 2) (p : PTm 1) :
    (ZB.ofNat F).val p (var 0) = ZT.ofNat (inst2 F p (var 0)) := by
  simp only [ZB.ofNat,ZB.val,ZT.ofNat,inst2,PTm.subst_zero]

theorem signed_prime_budget {M : PRAModel} {x : M.V}
    (f : ZT 2) (a b : PTm 2) (B L D N : PTm 1)
    (h : ∀ p : PTm 1, lt p N ∈ theory M x →
      (prime p ⟶ zle (ZT.ofNat D * f.subst ![p,var 0] + ZT.ofNat (inst2 b p (var 0)))
        (ZT.ofNat (inst2 a p (var 0)))) ∈ theory M x) :
    zle (ZT.ofNat D * (primeSignedPrices f B L).sum N (var 0) +
      ZT.ofNat (ap2 (sumF (b * primeLowerWeight B L)) N (var 0)))
      (ZT.ofNat (ap2 (sumF (a * primeWeight B L)) N (var 0))) ∈ theory M x := by
  have total := sum_zle_model (D := M) (x := x)
    (scalePrices (primeSignedPrices f B L) D + ZB.ofNat (b * primeLowerWeight B L))
    (ZB.ofNat (a * primeWeight B L)) N (var 0) (by
      intro p hp
      simp only [ZB.val_add,scalePrices_at,nat_at,inst2_mul,primeWeight_at,primeLowerWeight_at]
      ipra_derive [row := h p hp]
      have m := primeSignedPrices_masked f B L row
      ipra_zle zsl m)
  ipra_derive [total]
  refine IntOrder.zle_congr ?_ ?_ total
  · simp only [ZB.toZ_sum_add,scalePrices_sum,ZB.toZ_sum_ofNat,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  · simp only [ZB.toZ_sum_ofNat,ZT.toZ_ofNat]

#print axioms primeLowerWeight_at
#print axioms primeWeight_at
#print axioms signed_prime_budget

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
