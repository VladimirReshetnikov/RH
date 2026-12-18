import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProductHeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUnitResidual

/-! # The signed volume product of the uniform stack

The exponent at each prime is the negative valuation of the full
volume ratio multiplied by m·2^N, less both the order and the dyadic
slot allowances. All exponents are integral before taking the product.
There is no remaining test on individual primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainWeight (size column)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalFinitePart (finiteRow finiteRow_one)
open RationalGaussianEmbedding (scalarOne)
open private body body_at from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateUniform

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {s : Scale} {M L : PTm 1} {H : ZT 1}

def volumeExponent (V : PTm 2) (q p n v m D N : PTm 1) :=
  ZT.ofNat (Syn.shift m)*plainResidual V q p n v D N

theorem fee_volume (V : PTm 2) (u q p n v m D N : PTm 1)
    (hp : Δ ⊢[PRAAx] prime (var 0)) :
    let R := equalRows V scalarOne u q p n v m D N
    ZT.toZ Δ ((fees R one m).val (var 0) (var 1)) =
      ZT.toZ Δ (volumeExponent V q p n v m D N) := by
  intro R
  have h := residual_one V u q p n v m D N (var 1) hp
  rw [body_at,body_at] at h
  unfold R volumeExponent
  rw [equalRows_fees,ZT.toZ_mul,ZT.toZ_mul,h]

theorem real_unit (u N K m : PTm 1) :
    Γ ⊢[PRAAx] zle ((finiteRow scalarOne u N K).sum m (var 0)) (ZT.ofNat zero) := by
  refine zle_congr rfl ?_ (ZB.sum_zle _ 0 _ _ ?_)
  · simp [ZB.toZ_sum_zeroB]
  · ipra_enter [_hi]
    have e : (0 : ZB).val (var 0 : PTm 2) (var 1) = ZT.ofNat zero := by
      change (⟨inst2 zero _ _, inst2 zero _ _⟩ : ZT 2) = _
      rw [inst2_vars]
      rfl
    rw [e]
    exact finiteRow_one u N K _ _

theorem volume_product (V : PTm 2) (u q p n v m D : PTm 1)
    (hw : s.w = column M L) (hf : s.F = fact L)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L) :
    let R := equalRows V scalarOne u q p n v m D s.N
    let e := volumeExponent V q p n v m D s.N
    (Γ ⊢[PRAAx] le (size (fees R one m) s.N (var 0)) M) →
    (Γ ⊢[PRAAx] productQuote e s.N (s.U*s.F) s.c H) →
    (Γ ⊢[PRAAx] bound s ((finiteRow scalarOne u s.N s.K).sum m (var 0)) (fees R one m) H) := by
  intro R e mesh test
  refine bound_of_product hw hf ht hm hl mesh (real_unit _ _ _ _) ?_ test
  ipra_enter [_hi,hp]
  exact zle_congr (fee_volume V u q p n v m D s.N hp).symm rfl (zle_refl _)

#print axioms fee_volume
#print axioms real_unit
#print axioms volume_product

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
