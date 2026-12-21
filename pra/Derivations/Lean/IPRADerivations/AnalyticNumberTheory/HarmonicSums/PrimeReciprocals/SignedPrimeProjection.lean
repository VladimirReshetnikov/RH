import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFiniteValues
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedValuation

/-! # A common finite price for projected determinant pairings

The right test columns are integral and belong to the span of F.
Only the projection on that span has to be cleared. The metric, the
projection and both tests may depend on the factor and the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose subst_transpose)
open GRH.TerminalGainWeight (column)
open Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalLocalClearing (restrictionCost subst_restrictionCost det_floor)
open RationalMatrixAlgebra (matEq matMul integralRect subst_matEq subst_matMul subst_integralRect)
open RationalMatrixTraceAndProjectors (metricProjector subst_metricProjector)
open RationalMetricPairing (projected subst_projected projected_cost)
open RationalPrimeValuation (nonzero value subst_nonzero congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectedTest (p y H V X Y F B b k d : PTm n) (cap : ZT n) :=
  let z := determinant (projected H V X Y b k) k
  nonzero z ⋏ rationalEq y z ⋏ le d b ⋏ matEq (matMul F B b d k) Y b k ⋏
    integralRect p (matMul (transpose X b k) H k b b) k b ⋏ integralRect p Y b k ⋏
    zle (ZT.ofNat (restrictionCost p (metricProjector H V b k) F b b d)) cap

ipra_subst projectedTest [subst_nonzero,subst_determinant,subst_projected,subst_rationalEq,
  subst_matEq,subst_matMul,subst_integralRect,subst_transpose,subst_zle,ZT.subst_ofNat,
  subst_restrictionCost,subst_metricProjector]

theorem projected_bound {p y H V X Y F B b k d : PTm n} {cap : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] projectedTest p y H V X Y F B b k d cap) :
    Γ ⊢[PRAAx] zle (-(value p y)) cap := by
  unfold projectedTest at h
  ipra_rcases h as ⟨nz,read,wd,span,dual,int,price⟩
  have e := (congr_value p y _ hp nz read).andE₂
  have cost := projected_cost V hp wd span dual int
  have low := det_floor hp nz
  ipra_zle zsl price + sl cost + zsl low with ZT.toZ_eq e

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L : PTm 1} {β : ZT 1} {P : ZB}

theorem projected_family (hw : s.w = column M L) (q : PTm 2) (m : PTm 1)
    {H V X Y F B b k d : PTm 3} (price : Δ ⊢[PRAAx] bound s (ZT.ofNat zero) P β)
    (tests : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift s.N)) ⟶ prime (var 0) ⟶
        projectedTest (var 0) (inst2 q (var 1) (pairT (var 0) (var 2)))
          H V X Y F B b k d (P.val (var 0) (var 2))))) :
    Δ ⊢[PRAAx] (finiteValues q).each s m β := by
  refine finiteValues_each q m hw price ?_
  exact projected_bound Prf.hyp0 (step_of_all (step1_of_all tests))

#print axioms projected_bound
#print axioms projected_family

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
