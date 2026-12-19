import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChainRatios
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.EvaluationRatios
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalNaturalLogarithm

/-! # A common natural denominator for ratios

If one natural number H clears each local inverse ratio, use H
for every multiplier. There are no finite fees. Each real fee is
bounded by J whenever 1 ≤ H ≤ 2^J. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (matrix)
open Fermat (subst_prime)
open Primes (prime)
open Valuation (val)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalDeterminantPrimeIntegral (integralTerms)
open RationalLogarithmRate (scalarFactors under under_dyadic change_scale under_represents)
open RationalPrimeDivisibility (nat_integral)
open RationalPrimeValuation (integralFactors)
open RationalProductValues (regular capped charges_of_capped)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {K J H m N : PTm 1} {B : PTm 2}

def constantFamily (K J : PTm 1) : Family :=
  ⟨ZB.ofNat (Syn.shift (K*J)), ZB.ofNat zero, one⟩

private theorem arch_at (K J : PTm 1) :
    (constantFamily K J).arch.val (var 0) (var 1) = ZT.ofNat (Syn.shift (K*J)) := by
  change (constantFamily K J).arch.val (var 0) (Syn.shift (var 0)) = _
  simp only [constantFamily,ZB.val,ZB.ofNat,inst2_shift_var]
  rfl

theorem constant_each (s : Scale) (J m : PTm 1) :
    Γ ⊢[PRAAx] (constantFamily s.K J).each s m (ZT.ofNat (J*(s.U*s.F))) := by
  dsimp only [Family.each,factors]
  rw [arch_at]
  refine .allI (.impI ?_)
  refine zle_of_comb 0 ?_ (by znn)
  simp only [constantFamily,matrix,ZB3.rowBody,ZB.ofNat,ZB.toZ_sum,
    Syn.shift,PTm.subst_mul,ZT.subst_ofNat,ZT.subst_mul,ZT.toZ_add,ZT.toZ_mul,
    ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring_nf
  have cancel (Δ : List (Fm PTm 2)) (a : Groth (Q Δ)) : a - a = 0 := sub_self a
  exact cancel _ _

namespace ChainRatios

variable (d : ChainRatios)

def fixed (H : PTm 1) : ChainRatios := { d with h := natCode (var 1), u := H }

private theorem fixed_at {n : ℕ} (i x : PTm n) :
    inst2 (natCode (var 1)) i x = natCode x := by
  simp only [inst2,subst_natCode,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem fixed_real (m : PTm 1) (hk : Γ ⊢[PRAAx] le one K)
    (hh : Γ ⊢[PRAAx] le one H) (size : Γ ⊢[PRAAx] le H (pw two J)) :
    Γ ⊢[PRAAx] scalarFactors (d.fixed H).h (constantFamily K J).arch m (d.fixed H).u K (var 0) := by
  dsimp only [scalarFactors,fixed]
  rw [fixed_at,show Syn.shift (var 0 : PTm 1) = var 1 from rfl,arch_at]
  ipra_enter [_hi] with [hk,hh,size]
  refine under_represents (natCode_represents _) ?_
  have t := under_dyadic hh size (b := ZT.ofNat (Syn.subst (fun i => var i.succ) J)) (by ipra_zle 0)
  apply change_scale (le_refl one) hk t
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,Q.mk_one,map_one]
  ring

theorem fixed_tail (H m N : PTm 1) :
    Γ ⊢[PRAAx] integralFactors (d.fixed H).h m (d.fixed H).u N := by
  dsimp only [integralFactors,integralTerms,fixed]
  ipra_enter [hp,_late]
  ipra_enter [_hi] with [hp] using [subst_prime]
  rw [fixed_at]
  exact nat_integral _ _ hp

theorem fixed_costs (K J S : PTm 1) (hp : Δ ⊢[PRAAx] prime (var 0))
    (hh : Δ ⊢[PRAAx] le one (Syn.shift H))
    (hf : Δ ⊢[PRAAx] regular d.f (Syn.shift m) d.x)
    (hg : Δ ⊢[PRAAx] regular d.g (Syn.shift m) d.y)
    (hB : Δ ⊢[PRAAx] le B (val (var 0) (Syn.shift H)))
    (h : Δ ⊢[PRAAx] capped d.f d.g (var 0) B (Syn.shift m) d.x d.y) :
    Δ ⊢[PRAAx] (d.fixed H).costs (constantFamily K J) m S :=
  charges_of_capped (Syn.shift S) (pairT (var 0) (var 1)) (zero*one) hp hh hf hg hB h

#print axioms constant_each
#print axioms fixed_real
#print axioms fixed_tail
#print axioms fixed_costs

end ChainRatios
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
