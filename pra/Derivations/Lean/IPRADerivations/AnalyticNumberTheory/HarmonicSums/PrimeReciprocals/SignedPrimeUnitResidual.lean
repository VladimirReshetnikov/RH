import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateUniform
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBalancedRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeClearedFamily
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteUnitRows

/-! # The remaining weighted comparison for a unit multiplier

At every prime the contribution of the correction factors vanishes.
The logarithmic price is nonpositive, so a weighted comparison of
just the residual volume with the comparison rows suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform_at)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le weighted_value)
open GRH.TerminalGainWeight (column)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open RationalFinitePart (finiteRow finiteRow_one total_one)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (value)
open RationalProductValues (pairedOrder)
open Valuation (val)
open private body from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateUniform

variable {Γ : List (Fm PTm 1)} {k : ℕ} {Δ : List (Fm PTm k)} {ℓ : PTm k}

def plainResidual (V : PTm 2) (q p n v D N : PTm 1) : ZT 2 :=
  let l := var 0
  let b := val l (Syn.shift (pairedOrder q p (num 4)))
  (-(ZT.ofNat (pw two (Syn.shift N)) * value l V)) -
    ZT.ofNat (Syn.shift v * Syn.shift n * share l (Syn.shift D) b (Syn.shift N))

def residualColumn (V : PTm 2) (q p n v D N : PTm 1) : ZB :=
  let z := plainResidual V q p n v D N
  ⟨sndB z.pos,sndB z.neg⟩

theorem residualColumn_at (V : PTm 2) (q p n v D N : PTm 1) (l x : PTm k) :
    (residualColumn V q p n v D N).val l x =
      (plainResidual V q p n v D N).subst ![l,sndT x] := by
  dsimp only [residualColumn,ZB.val]
  rw [inst2_sndB,inst2_sndB]
  rfl

theorem residual_one (V : PTm 2) (u q p n v m D N : PTm 1) (x : PTm k)
    (hp : Δ ⊢[PRAAx] prime ℓ) :
    ZT.toZ Δ ((body (residual V scalarOne u q p n v m D N)).val ℓ x) =
      ZT.toZ Δ ((body (plainResidual V q p n v D N)).val ℓ x) := by
  change ZT.toZ Δ ((residual V scalarOne u q p n v m D N).subst ![ℓ,x]) =
    ZT.toZ Δ ((plainResidual V q p n v D N).subst ![ℓ,x])
  simp only [residual,plainResidual,ZT.subst_sub,ZT.subst_mul,RationalProductValues.subst_total,
    subst_pairT,Syn.subst_var,Matrix.cons_val_zero,ZT.toZ_sub,ZT.toZ_mul]
  rw [total_one _ _ _ hp]
  ring

theorem equalRows_one (V : PTm 2) (u q p n v m D N : PTm 1) (x : PTm k)
    (hp : Δ ⊢[PRAAx] prime ℓ) :
    ZT.toZ Δ ((row (equalRows V scalarOne u q p n v m D N) one).val ℓ x) =
      ZT.toZ Δ ((residualColumn V q p n v D N).val ℓ x) := by
  unfold equalRows
  rw [row_at,weighted_value,ZT.toZ_mul,ZT.toZ_eq (uniform_at _ _ _ _ _),ZT.toZ_mul,
    residual_one _ _ _ _ _ _ _ _ _ _ hp,residualColumn_at]
  simp only [ZT.toZ_ofNat,inst2,scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  change _ = ZT.toZ Δ ((body (plainResidual V q p n v D N)).val ℓ (sndT x))
  simp

def residualBudget (s : Scale) (A B : ZB) (v : PTm 1) (H : ZT 1) :=
  zle (ZT.ofNat s.U * (total s A - ZT.ofNat v * total s B)) (ZT.ofNat s.c * H)

theorem balanced_of_unit (V : PTm 2) (u q p n v m D N K : PTm 1) {s : Scale}
    {M L t : PTm 1} {B : ZB} {H : ZT 1} (hw : s.w = column M L)
    (h : Γ ⊢[PRAAx] residualBudget s (residualColumn V q p n v D N) B t H) :
    Γ ⊢[PRAAx] balancedBudget s (realAt (finiteRow scalarOne u N K))
      (row (equalRows V scalarOne u q p n v m D N) one) B t H := by
  let A := row (equalRows V scalarOne u q p n v m D N) one
  let C := residualColumn V q p n v D N
  have primeCost : Γ ⊢[PRAAx] primeMajorant A C s.N := by
    unfold primeMajorant
    ipra_enter [_hi,hp]
    exact zle_congr (equalRows_one V u q p n v m D N _ hp).symm rfl (zle_refl _)
  have localCost : Γ ⊢[PRAAx] zle (total s A) (total s C) := by
    unfold total
    rw [hw]
    exact weighted_column_le _ _ _ _ _ primeCost
  have arch : Γ ⊢[PRAAx] zle (realAt (finiteRow scalarOne u N K)) (ZT.ofNat zero) :=
    finiteRow_one u N K _ _
  unfold residualBudget at h
  unfold balancedBudget
  ipra_zle 𝔞 s.K*zsl h + 𝔞 (s.U*s.F*s.c)*zsl arch + 𝔞 (s.K*s.U)*zsl localCost

#print axioms residual_one
#print axioms equalRows_one
#print axioms balanced_of_unit

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
