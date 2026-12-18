import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.EvaluationRatios
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuaternionCenter
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricProduct

/-! # A denominator from the orders of two multiplicative groups

A comparison can use either order at each prime. The same product
clears both choices, regardless of which one was used. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul)
open GaussianGeometricProduct (predecessor_le)
open RationalCenteredFrame (pred_positive)
open RationalScaleValuation (val_power)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p ℓ b J d : PTm n}

def pairedOrder (q p e : PTm n) := pw (pred q*pred p) e

ipra_subst pairedOrder

theorem paired_positive (e : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (pairedOrder q p e) :=
  pw_one_le (Common.one_le_mul _ _ (pred_positive hq) (pred_positive hp)) e

theorem paired_value (e : PTm n) (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] val ℓ (pairedOrder q p e) ≐ e*(val ℓ (pred q)+val ℓ (pred p)) := by
  have h := pred_positive hq
  have k := pred_positive hp
  exact (val_power ℓ _ e hl (Common.one_le_mul _ _ h k)).eqTrans (congrMul (.eqRefl e)
    (val_mul hl (Common.pos_of_one_le h) (Common.pos_of_one_le k)))

theorem paired_cap {f g E i T δ e : PTm n} {x y : ZT n}
    (hl : Γ ⊢[PRAAx] prime ℓ) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hf : Γ ⊢[PRAAx] nonzero f) (hg : Γ ⊢[PRAAx] nonzero g)
    (hi : Γ ⊢[PRAAx] le one i) (hE : Γ ⊢[PRAAx] le one E) (small : Γ ⊢[PRAAx] lt δ T)
    (eval : Γ ⊢[PRAAx] ZT.eq (x-y) (ZT.ofNat (E*i)*value ℓ (divide g f)))
    (cap : Γ ⊢[PRAAx] zle (ZT.ofNat T*(x-y)) (ZT.ofNat E*ZT.ofNat (T*(e*val ℓ (pred q))+δ)) ⋎
      zle (ZT.ofNat T*(x-y)) (ZT.ofNat E*ZT.ofNat (T*(e*val ℓ (pred p))+δ))) :
    Γ ⊢[PRAAx] zle (value ℓ g-value ℓ f) (ZT.ofNat (val ℓ (pairedOrder q p e))) := by
  have eq := paired_value e hl hq hp
  refine ratio_bound hl hf hg hi hE small eval ?_
  ipra_cases cap as [a,b] with [eq]
  · ipra_zle zsl a + 𝔞 (E*T*e*val ℓ (pred p)) with 𝔞 (E*T)*natEq eq
  · ipra_zle zsl b + 𝔞 (E*T*e*val ℓ (pred q)) with 𝔞 (E*T)*natEq eq

theorem paired_size (e : PTm n) (hb : Γ ⊢[PRAAx] le b (pw two J))
    (hq : Γ ⊢[PRAAx] le q (pw b d)) (hp : Γ ⊢[PRAAx] le p (pw b d)) :
    Γ ⊢[PRAAx] le (pairedOrder q p e) (pw two ((J*d+J*d)*e)) := by
  have h := le_congr (.eqRefl _) (pw_pow two J d) (pw_le_pw d hb)
  have k := Common.mul_le_mul (le_trans (predecessor_le _) (le_trans hq h))
    (le_trans (predecessor_le _) (le_trans hp h))
  exact le_congr (.eqRefl _) (pw_pow two _ _) (pw_le_pw e
    (le_congr (.eqRefl _) (pw_add two _ _).eqSymm k))

#print axioms paired_value
#print axioms paired_size
#print axioms paired_cap

end LeanProofs.IPRA.Analysis.RationalProductValues
