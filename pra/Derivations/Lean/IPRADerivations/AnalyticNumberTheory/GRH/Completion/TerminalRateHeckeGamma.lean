import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierTransfer
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSquareRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePadding

/-! # Auxiliary scalar estimate from the individual ramified ratios

The normalized scalar has reference absolute value one. At a finite
prime, its inverse squared norm is a unit times a square of ratios.
The correction is the square of the product of the individual real
multipliers. Its single rounding unit fits in the ramified allowance.
-/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open SignedPrimeHeight (Family Scale SquareRatios allowance bound square squareRow transferMesh transfer_on_mesh)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open RationalPrimeValuation (integralFactors)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (size size_add column)
open TerminalEmbeddingSource (fees)
open TerminalDeterminantProduct (localBounds)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)

variable {Γ : List (Fm PTm 1)}

def gammaRow (z : Chart) := fees z.gamma one z.degree

def gammaError (z : Chart) (A : Family) (n : PTm 1) := squareRow A n + -gammaRow z

def jointChart (z : Chart) (W : ZB) (A : Family) (n : PTm 1) :=
  reserveChart z (W+gammaError z A n)

theorem joint_mass (s : Inputs) (x t B p I r v E : PTm 1) (z : Chart) (W : ZB)
    (A : Family) (n : PTm 1) (hd : Γ ⊢[PRAAx] le one (denominator s x t B))
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power)
    (hv : Γ ⊢[PRAAx] le one v) :
    let o := data s x t B p
    let c := schedule s x t B p I r (jointChart z W A n)
    let P := scale o z (denominator s x t B) E c.mesh c.horizon
    let T := fact o.far*E*fact c.horizon
    Γ ⊢[PRAAx] le (two*size W (z.extent o) (var 0)) (z.clearing*c.mesh*v) ⋏
      allowance P (gammaError z A n) one c.mesh T := by
  intro o c P T
  let X := gammaError z A n
  let N := z.extent o
  have h : Γ ⊢[PRAAx] le (two*size (W+X) N (var 0)) (z.clearing*c.mesh*one) :=
    reserved_mass s x t B p I r one z (W+X) hd degree power (le_refl _)
  have eq := size_add (Γ := Γ) W X N (var 0)
  have small : Γ ⊢[PRAAx] le (size X N (var 0)) (z.clearing*c.mesh) := by
    ipra_le! with [h,eq]
  ipra_split
  · ipra_le! with [h,eq,mul_le_mul_left (z.clearing*c.mesh) hv]
  change Γ ⊢[PRAAx] le (P.U*one*P.F*size X N (var 0)) (z.clearing*c.mesh*(P.U*P.F))
  ipra_le! with [small]

private theorem price_square {s : Scale} {A : Family} {n m r N T b : PTm 1} {a : ZT 1}
    (size : Γ ⊢[PRAAx] le (num 4*pairs m r*N) b) (hb : Γ ⊢[PRAAx] le two b)
    (h : Γ ⊢[PRAAx] ramified s A n m r N T) (norm : Γ ⊢[PRAAx] zle a (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] bound s (a+ZT.ofNat two*A.archSum n) (squareRow A n)
      (ZT.ofNat (T*b)-ZT.ofNat T) := by
  have row := Family.sum (A := A) (s := s) (m := n) (H := ZT.ofNat (N*T)) h.andE₂
  have paid := square (s := s) (a := A.archSum n) (A := A.feeSum n)
    (H := ZT.ofNat n*ZT.ofNat (N*T)) row
  have spare : Γ ⊢[PRAAx] le (two*n*N+one) b := by
    ipra_le! with [size,hb,mul_le_mul_right N h.andE₁]
  unfold bound at paid ⊢
  unfold squareRow
  ipra_zle zsl paid + 𝔞 (s.U*s.F*s.c)*zsl norm + 𝔞 (s.K*s.c*T)*sl spare

/-- The auxiliary ratio estimate before the finite fee is rounded.
The prescribed mesh can come from the powered principal norm. -/
theorem gamma_bound_of_local (V : Scale) (M L : PTm 1) (A : Family) (n : PTm 1)
    (d : SquareRatios) (R : ZB) (a : ZT 1) {m r N b : PTm 1}
    (hw : V.w = column M L) (hf : V.F = fact L)
    (hd : Γ ⊢[PRAAx] le one V.K) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*V.N) L)
    (size : Γ ⊢[PRAAx] le (num 4*pairs m r*N) b) (hb : Γ ⊢[PRAAx] le two b)
    (normalized : Γ ⊢[PRAAx] zle a (ZT.ofNat zero))
    (rows : Γ ⊢[PRAAx] ramified V A n m r N (V.U*V.F))
    (real : Γ ⊢[PRAAx] scalarFactors d.h A.arch n d.u V.K (var 0))
    (tail : Γ ⊢[PRAAx] integralFactors d.h n d.u V.N)
    (localTest : Γ ⊢[PRAAx] localBounds R (squareRow A n) (d.multiplier n) V.c V.N (var 0))
    (mass : Γ ⊢[PRAAx] transferMesh V R (squareRow A n) (d.multiplier n) M one (V.U*V.F)) :
    Γ ⊢[PRAAx] bound V a R (ZT.ofNat (V.U*V.F*b)) := by
  have price := price_square size hb rows normalized
  have room : Γ ⊢[PRAAx] le (V.U*V.F*one) (V.U*V.F) :=
    le_congr (Common.mul_one_right (V.U*V.F)).eqSymm (.eqRefl _) (le_refl _)
  have pay := transfer_on_mesh hw hf hd hm hl (d.under_multiplier (A := A) hd real)
    (d.tail tail) localTest room mass price
  exact SignedPrimeHeight.mono pay (le_refl _) (le_refl _) (by ipra_zle 0)

theorem gamma_of_local (s : Inputs) (x t B p I r E : PTm 1) (z : Chart) (a : Arch) (W : ZB)
    (A : Family) (n : PTm 1) (d : SquareRatios)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power)
    (normalized : Γ ⊢[PRAAx] zle a.gamma (ZT.ofNat zero)) :
    let o := data s x t B p
    let K := denominator s x t B
    let y := jointChart z W A n
    let c := schedule s x t B p I r y
    let T := fact o.far*E*fact c.horizon
    let P := scale o z K E c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] ramified P A n o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] scalarFactors d.h A.arch n d.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors d.h n d.u (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (gammaRow z) (squareRow A n) (d.multiplier n)
      z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro o K y c T P b rows real tail localTest
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have mass := (joint_mass s x t B p I r one E z W A n hd degree power (le_refl _)).andE₂
  have schedule := scheduled_mass (Γ := Γ) s x t B p I r y
  have hm : Γ ⊢[PRAAx] le one c.mesh :=
    le_trans hd (le_trans (le_congr (Common.mul_one_right _)
      (.eqRefl _) (mul_le_mul_left _ (by ipra_le!))) schedule.andE₁)
  have geometry := TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB
  have hb : Γ ⊢[PRAAx] le two o.base := le_trans (le_base_pw (Common.one_le_succ (num 33)))
    geometry.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have pay := gamma_bound_of_local P c.mesh c.horizon A n d (gammaRow z) a.gamma
    rfl rfl hd hm schedule.andE₂ (scalar_size s x t B p srcF srcG large hB) hb normalized
    rows real tail localTest (.orI₁ mass)
  have level := (cofinal s x t B p T right srcF srcG large hB).andE₁
  exact auxiliary_price o z a K E c.mesh c.horizon _ degree power hE level pay

theorem gamma_of_ratios (s : Inputs) (x t B p I r E : PTm 1) (z : Chart) (a : Arch) (W : ZB)
    (A : Family) (n : PTm 1) (d : SquareRatios)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power)
    (normalized : Γ ⊢[PRAAx] zle a.gamma (ZT.ofNat zero)) :
    let o := data s x t B p
    let K := denominator s x t B
    let y := jointChart z W A n
    let c := schedule s x t B p I r y
    let T := fact o.far*E*fact c.horizon
    let P := scale o z K E c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] ramified P A n o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] scalarFactors d.h A.arch n d.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors d.h n d.u (z.extent o)) →
    (Γ ⊢[PRAAx] d.tests A (gammaRow z) n z.clearing (z.extent o)) →
    (Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro o K y c T P b rows real tail tests
  exact gamma_of_local s x t B p I r E z a W A n d right srcF srcG large hB hE degree power
    normalized rows real tail (d.local_bounds (regular_of_scalarFactors real) tests)

#print axioms joint_mass
#print axioms gamma_bound_of_local
#print axioms gamma_of_local
#print axioms gamma_of_ratios

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
