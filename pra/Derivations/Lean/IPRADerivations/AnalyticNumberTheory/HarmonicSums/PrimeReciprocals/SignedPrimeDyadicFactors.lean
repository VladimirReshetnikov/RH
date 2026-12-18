import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantRatios
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDominance
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadic
import IPRADerivations.Foundations.SignedUniformColumns

/-! # The finite fee for slots with a common denominator

For a valuation in (1/c)ℤ the dyadic error becomes ⌊c/2^ℓ⌋ after
clearing. Charge this much at each prime ℓ for every slot. This
increases the price by two independently of c and the cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform uniform_at)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_shift)
open GRH.TerminalGainWeight (column)
open PolynomialBisection (zle_congr zle_refl)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm n)} {s : Scale} {M L J N : PTm 1}

def dyadicFamily (K J c : PTm 1) : Family :=
  { constantFamily K J with finite := uniform (dyadicRow c) one }

theorem dyadic_slot (K J c : PTm 1) (i p x : PTm n) :
    let A := dyadicFamily K J c
    Δ ⊢[PRAAx] ZT.eq ((weighted A.finite A.weight).val i (pairT p x)) ((dyadicRow c).val p x) := by
  intro A
  apply ZT.derive
  rw [weighted_value]
  change ZT.toZ Δ (ZT.ofNat (inst2 one i (pairT p x))*
    (uniform (dyadicRow c) one).val i (pairT p x)) = _
  rw [ZT.toZ_mul,ZT.toZ_eq (uniform_at _ _ _ _ _)]
  simp [inst2,scalarAt,ZT.toZ_mul,ZT.toZ_ofNat]

theorem dyadic_fees {Ξ : List (Fm PTm 2)} (K J c m : PTm 1) :
    Ξ ⊢[PRAAx] ZT.eq (((dyadicFamily K J c).feeSum m).val (var 0) (var 1))
      (ZT.ofNat (Syn.shift m * quo (Syn.shift c) (pw two (var 0)))) := by
  apply ZT.derive
  rw [Family.feeSum,dyadicFamily,constantFamily]
  rw [ZT.toZ_eq (Foundations.SignedUniformColumns.total (dyadicRow c) m one _ _),dyadic_at]
  rw [at_shift,at_shift]
  simp only [Syn.shift,PTm.subst_mul,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,one,PTm.subst_succ,
    PTm.subst_zero]
  simp

theorem dyadic_each (m : PTm 1) (hw : s.w = column M L) (hf : s.F = fact L)
    (h : Γ ⊢[PRAAx] le (J+two) N) :
    Γ ⊢[PRAAx] (dyadicFamily s.K J s.c).each s m (ZT.ofNat (N*(s.U*s.F))) := by
  have price : Γ ⊢[PRAAx] bound s (ZT.ofNat (s.K*J)) (dyadicRow s.c) (ZT.ofNat (N*(s.U*s.F))) := by
    have d := dyadic_price (Δ := Γ) hw hf
    unfold bound at d ⊢
    ipra_zle zsl d + 𝔞 (s.K*s.c*s.U*s.F)*sl h
  apply Family.each_of_bound _ hw price
  unfold Family.dominated
  ipra_enter [_hi]
  refine .andI ?_ ?_
  · change _ ⊢[PRAAx] zle ((constantFamily s.K J).arch.val (var 0) (Syn.shift (var 0))) _
    simp only [constantFamily,ZB.val,ZB.ofNat,inst2_shift_var]
    simp only [Syn.shift,PTm.subst_mul]
    exact zle_refl _
  · unfold Family.below
    ipra_enter [_hp,_prime]
    exact zle_congr (ZT.toZ_eq (dyadic_slot s.K J s.c _ _ _)).symm rfl (zle_refl _)

#print axioms dyadic_fees
#print axioms dyadic_each

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
