import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedDivisor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDivisor

/-! # A common denominator for a family of projected pairings

An independent frame F fixes the saturated lattice on which the
projection is tested. The restricted graph divisor measures its index
at every prime. A single positive multiple of all those divisors
supplies the complete finite price. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open FactorVector (subst_dvd)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainWeight (column)
open Primes (prime)
open Products (fact)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalLocalClearing (restrictedDivisor restrictedDivisor_pos restrictedDivisor_val
  subst_restrictedDivisor)
open RationalLocalLattice (width_le)
open RationalMatrixAlgebra (matEq matMul integralRect subst_matEq subst_matMul subst_integralRect)
open RationalMatrixTraceAndProjectors (metricProjector subst_metricProjector)
open RationalMetricPairing (projected subst_projected)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open Valuation (val)
open ValuationAdd (val_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectionDivides (p y H V X Y F B b k d D : PTm n) :=
  let z := determinant (projected H V X Y b k) k
  nonzero z ⋏ rationalEq y z ⋏ fullColumns F b d ⋏ matEq (matMul F B b d k) Y b k ⋏
    integralRect p (matMul (transpose X b k) H k b b) k b ⋏ integralRect p Y b k ⋏
    dvd (restrictedDivisor (metricProjector H V b k) F b b d) D

ipra_subst projectionDivides [subst_nonzero,subst_determinant,subst_projected,subst_rationalEq,
  subst_matEq,subst_matMul,subst_integralRect,subst_transpose,subst_fullColumns,
  subst_dvd,subst_restrictedDivisor,subst_metricProjector]

theorem projection_test {p y H V X Y F B b k d D : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] projectionDivides p y H V X Y F B b k d D) :
    Γ ⊢[PRAAx] projectedTest p y H V X Y F B b k d (ZT.ofNat (val p D)) := by
  unfold projectionDivides at h
  ipra_rcases h as ⟨nz,read,rank,span,dual,int,div⟩
  have cap := val_mono hp.andE₁ (Common.pos_of_one_le (restrictedDivisor_pos _ _ _ _ _))
    (Common.pos_of_one_le hd) div
  have price := le_congr (restrictedDivisor_val _ _ hp rank) (.eqRefl _) cap
  exact .andI nz (.andI read (.andI (width_le rank) (.andI span
    (.andI dual (.andI int (by ipra_zle sl price))))))

variable {Δ : List (Fm PTm 1)} {s : Scale} {D C M L β : PTm 1}

theorem projected_divisor (hw : s.w = column M L) (q : PTm 2) (m : PTm 1)
    {H V X Y F B b k d : PTm 3}
    (hd : Δ ⊢[PRAAx] le one D) (cap : Δ ⊢[PRAAx] le D (pw two C))
    (pay : Δ ⊢[PRAAx] le (s.U*fact L*(C+C)) (s.c*β))
    (tests : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift s.N)) ⟶ prime (var 0) ⟶
        projectionDivides (var 0) (inst2 q (var 1) (pairT (var 0) (var 2)))
          H V X Y F B b k d (scalarAt D (var 2))))) :
    Δ ⊢[PRAAx] (finiteValues q).each s m (ZT.ofNat β) := by
  refine projected_family hw q m (H := H) (V := V) (X := X) (Y := Y) (F := F) (B := B)
    (b := b) (k := k) (d := d) (valuation_price hw hd cap pay) ?_
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  rw [valuation_at]
  have t := tests.allOpen.wk.impE (Prf.hyp0 (φ := lt (var 0) (Syn.shift m)))
  have shifted : Δ ⊢[PRAAx] le one (scalarAt D (var 0)) := by
    rw [GRH.TerminalGainPrice.at_variable]
    exact hd
  refine projection_test Prf.hyp0 ?_ ((t.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)
  have hh := shifted.shift.wk (ψ := lt (var 0) (Syn.shift m))
  have hh₂ := hh.shift
  simp only [Fm.shift,subst_le,one,PTm.subst_succ,PTm.subst_zero,
    GRH.SignedGammaWindowSelection.Grid.subst_scalarAt,Syn.subst_var] at hh₂
  exact hh₂.wk.wk

#print axioms projection_test
#print axioms projected_divisor

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
