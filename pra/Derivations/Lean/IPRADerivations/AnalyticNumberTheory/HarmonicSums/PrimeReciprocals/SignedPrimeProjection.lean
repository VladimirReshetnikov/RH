import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDominance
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
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column)
open Primes (prime)
open PolynomialBisection (zle_congr zle_refl)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalLocalClearing (restrictionCost subst_restrictionCost det_floor)
open RationalMatrixAlgebra (matEq matMul integralRect subst_matEq subst_matMul subst_integralRect)
open RationalMatrixTraceAndProjectors (metricProjector subst_metricProjector)
open RationalMetricPairing (projected subst_projected projected_cost)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Archimedean cost zero, finite cost the negative valuation of
`q(i,(p,x))` at the prime p. -/
def finiteValues (q : PTm 2) : Family :=
  let h := value (fstT (var 1)) q
  ⟨0,⟨h.neg,h.pos⟩,one⟩

theorem finiteValues_at (q : PTm 2) (i p x : PTm n) :
    let A := finiteValues q
    Γ ⊢[PRAAx] ZT.eq ((weighted A.finite A.weight).val i (pairT p x))
      (-(value p (inst2 q i (pairT p x)))) := by
  intro A
  have e : A.finite.val i (pairT p x) = -(value (fstT (pairT p x)) (inst2 q i (pairT p x))) := by
    change (-(value (fstT (var 1)) q)).subst ![i,pairT p x] = _
    simp only [ZT.subst_neg,subst_value,subst_fstT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst2]
  apply ZT.derive
  rw [weighted_value,e]
  have oneEq : inst2 A.weight i (pairT p x) = one := by simp [A,finiteValues,inst2]
  rw [oneEq,ZT.toZ_mul,ZT.toZ_ofNat]
  have read : Γ ⊢[PRAAx] ZT.eq (value (fstT (pairT p x)) (inst2 q i (pairT p x)))
      (value p (inst2 q i (pairT p x))) := by
    ipra_rw [fst_pair p x] using [ZT.subst_eq,subst_value]
    exact ZT.derive rfl
  simp only [ZT.toZ_neg,ZT.toZ_eq read,Q.mk_one,map_one,_root_.one_mul]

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
  apply Family.each_of_bound _ hw price
  unfold Family.dominated Family.below
  ipra_enter [hi]
  refine .andI ?_ ?_
  · have zero_at : (finiteValues q).arch.val (var 0 : PTm 2) (var 1) = ZT.ofNat zero := by
      change (⟨inst2 zero _ _,inst2 zero _ _⟩ : ZT 2) = _
      simp [inst2,ZT.ofNat]
    rw [zero_at]
    exact zle_refl _
  have t := tests.allOpen.wk.impE hi
  refine .allI (.impI (.impI ?_))
  exact zle_congr (ZT.toZ_eq (finiteValues_at q (var 1) (var 0) (var 2))).symm rfl
    (projected_bound Prf.hyp0 ((t.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0))

#print axioms projected_bound
#print axioms projected_family

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
