import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedDivisor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeExactDivisor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjection

/-! # Heights of the actual determinants of projected test pairings

Generate the scalar code directly from the tests. At each prime one
can use integral columns and dual rows, or an integral operator on the
image of V. Only the local part of each restricted projection
divisor must divide the common integer, since the projection
itself may depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalGainWeight (column)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalDeterminantPrimeIntegral (integral)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (restrictedDivisor restrictedDivisor_pos restrictedDivisor_val
  restrictionCost det_floor)
open RationalLocalLattice (width_le)
open RationalLogarithmRate (under)
open RationalMatrixAlgebra (matEq matMul integralRect)
open RationalMatrixTraceAndProjectors (metricProjector metricGram subst_metricGram)
open RationalMetricPairing (pairing testProduct projected subst_projected subst_testProduct
  projected_cost value_projected projected_image_floor)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open Valuation (val)
open ValuationAdd (dvd_of_le_val le_val_of_dvd val_mono)

structure Projection (n : ℕ) where
  H : PTm n
  V : PTm n
  X : PTm n
  Y : PTm n
  F : PTm n
  B : PTm n
  U : PTm n
  b : PTm n
  k : PTm n
  d : PTm n

namespace Projection

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atEntry (A : Projection 2) (i x : PTm n) : Projection n :=
  ⟨inst2 A.H i x,inst2 A.V i x,inst2 A.X i x,inst2 A.Y i x,inst2 A.F i x,
    inst2 A.B i x,inst2 A.U i x,inst2 A.b i x,inst2 A.k i x,inst2 A.d i x⟩

def scalar (A : Projection n) := determinant (projected A.H A.V A.X A.Y A.b A.k) A.k
def gram (A : Projection n) := determinant (metricGram A.H A.V A.b A.k) A.k
def cross (A : Projection n) := testProduct A.H A.V A.X A.Y A.b A.k

theorem scalar_at (A : Projection 2) (i x : PTm n) :
    inst2 A.scalar i x = (A.atEntry i x).scalar := by
  simp only [scalar,inst2,atEntry,subst_determinant,subst_projected]

theorem gram_at (A : Projection 2) (i x : PTm n) :
    inst2 A.gram i x = (A.atEntry i x).gram := by
  simp only [gram,inst2,atEntry,subst_determinant,subst_metricGram]

theorem cross_at (A : Projection 2) (i x : PTm n) :
    inst2 A.cross i x = (A.atEntry i x).cross :=
  subst_testProduct _ _ _ _ _ _ _

def inputs (A : Projection n) (p : PTm n) :=
  (integralRect p (matMul (transpose A.X A.b A.k) A.H A.k A.b A.b) A.k A.b ⋏
    integralRect p A.Y A.b A.k) ⋎
  (integral p (determinant (pairing A.H A.X A.V A.b A.k) A.k) ⋏
    integralRect p A.U A.b A.b ⋏ matEq A.Y (matMul A.U A.V A.b A.b A.k) A.b A.k)

def geometry (A : Projection n) (p : PTm n) :=
  nonzero A.gram ⋏ nonzero A.cross ⋏ fullColumns A.F A.b A.d ⋏
    matEq (matMul A.F A.B A.b A.d A.k) A.Y A.b A.k ⋏ A.inputs p

def cost (A : Projection n) (p : PTm n) :=
  restrictionCost p (metricProjector A.H A.V A.b A.k) A.F A.b A.b A.d

def checks (A : Projection n) (p D : PTm n) :=
  A.geometry p ⋏ dvd (pw p (A.cost p)) D

variable {A : Projection n} {p D : PTm n}

theorem checks_of_cost (hp : Γ ⊢[PRAAx] prime p)
    (g : Γ ⊢[PRAAx] A.geometry p) (price : Γ ⊢[PRAAx] le (A.cost p) (val p D)) :
    Γ ⊢[PRAAx] A.checks p D :=
  .andI g (dvd_of_le_val hp.andE₁ price)

theorem checks_of_divisor (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] A.geometry p)
    (div : Γ ⊢[PRAAx] dvd (restrictedDivisor (metricProjector A.H A.V A.b A.k) A.F A.b A.b A.d) D) :
    Γ ⊢[PRAAx] A.checks p D := by
  have cap := val_mono hp.andE₁ (Common.pos_of_one_le (restrictedDivisor_pos _ _ _ _ _))
    (Common.pos_of_one_le hd) div
  exact checks_of_cost hp g (le_congr
    (restrictedDivisor_val _ A.b hp g.andE₂.andE₂.andE₁) (.eqRefl _) cap)

theorem valuation (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] A.checks p D) :
    Γ ⊢[PRAAx] nonzero A.scalar ⋏
      ZT.eq (value p A.gram+value p A.scalar) (value p A.cross) :=
  value_projected hp h.andE₁.andE₁ h.andE₁.andE₂.andE₁

theorem floor (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] A.checks p D) :
    Γ ⊢[PRAAx] zle (-value p A.scalar) (ZT.ofNat (val p D)) := by
  have nz := (valuation hp h).andE₁
  have price := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le hd) h.andE₂
  have geo := h.andE₁
  unfold geometry at geo
  ipra_rcases geo as ⟨g,t,f,span,test⟩
  have bound : Γ ⊢[PRAAx] zle (-value p A.scalar)
      (ZT.ofNat (A.cost p)) := by
    unfold inputs at test
    ipra_cases test as [cols,act] with [hp,nz,g,t,f,span]
    · have small := projected_cost A.V hp (width_le f) span cols.andE₁ cols.andE₂
      unfold cost scalar
      ipra_zle zsl (det_floor hp nz) + sl small
    exact projected_image_floor hp g t f span act.andE₁ act.andE₂.andE₁ act.andE₂.andE₂
  ipra_zle zsl bound + sl price

def tests (A : Projection 2) (m N D : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶ prime (var 0) ⟶
      (A.atEntry (var 1) (pairT (var 0) (var 2))).checks (var 0) (scalarAt D (var 2))))

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L m β : PTm 1}

theorem height (A : Projection 2) {d : PTm 1} (hw : s.w = column M L)
    (hu : Δ ⊢[PRAAx] le one s.U) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M*s.N) L)
    (price : Δ ⊢[PRAAx] under d one (s.U*fact L) (ZT.ofNat (s.c*β)))
    (test : Δ ⊢[PRAAx] A.tests m s.N d) :
    Δ ⊢[PRAAx] (finiteValues A.scalar).each s m (ZT.ofNat β) := by
  apply Family.each_of_bound _ hw (valuation_price_exact hw hu hm hl price)
  unfold Family.dominated Family.below
  have pos : Δ ⊢[PRAAx] le one (scalarAt d (var 0)) := by
    rw [GRH.TerminalGainPrice.at_variable]
    exact price.andE₁.andE₁
  ipra_enter [hi]
  refine .andI ?_ ?_
  · have zero_at : (finiteValues A.scalar).arch.val (var 0 : PTm 2) (var 1) = ZT.ofNat zero := by
      change (⟨inst2 zero _ _,inst2 zero _ _⟩ : ZT 2) = _
      simp [inst2,ZT.ofNat]
    rw [zero_at]
    exact zle_refl _
  have t := test.allOpen.wk.impE hi
  have positive := (pos.shift.wk (ψ := lt (var 0) (Syn.shift m))).shift
  simp only [Fm.shift,subst_le,one,PTm.subst_succ,PTm.subst_zero,subst_scalarAt,Syn.subst_var] at positive
  refine .allI (.impI (.impI ?_))
  rw [valuation_at]
  refine zle_congr (ZT.toZ_eq (finiteValues_at A.scalar (var 1) (var 0) (var 2))).symm rfl ?_
  rw [scalar_at]
  exact floor Prf.hyp0 positive.wk.wk ((t.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

#print axioms checks_of_cost
#print axioms checks_of_divisor
#print axioms valuation
#print axioms floor
#print axioms height

end Projection
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
