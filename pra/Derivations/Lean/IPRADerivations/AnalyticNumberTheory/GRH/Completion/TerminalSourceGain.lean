import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCopies
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeExponent

/-! Connect the source valuation floors to the ceiling price. The
local gain already includes the lifts. The determinant repeats the
floors twice per selected column. The same rounded exponents must
appear in the source sum and the prime logarithm of the signed table. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open GammaEulerMesh (factorial_positive)
open Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainCopies (copies repeated)
open TerminalGainFold (weighted)
open TerminalGainPrice (charge target from_column at_variable)
open TerminalGainWeight (column mask)
open TerminalOrbitCeiling (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (denominator)
open Valuation (isP isP_01)

variable {Γ : List (Fm PTm 1)}

def copiesAt (s : SourceData) (r : PTm 1) := copies s.rounded (two*r)
def scale (s : SourceData) := denominator s.far s.baseLogDen
def mesh (s : SourceData) (r N D : PTm 1) := charge (copiesAt s r) N (var 0) D
def length (s : SourceData) (r N D : PTm 1) := mesh s r N D*N
def norm (z : Data) (s : SourceData) (r N : PTm 1) := z.withGains (copiesAt s r) N

def supported (s : SourceData) (w : PTm 2) (M L N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 w (var 0) (Syn.shift (var 0))) (inst2 (column M L) (var 0) (Syn.shift (var 0)))) ⋏
  ZT.eq ((weighted s.rounded w).sum N (var 0)) ((weighted s.rounded (column M L)).sum N (var 0))

def enough (s : SourceData) (w : PTm 2) (r N D U V : PTm 1) (b : ZT 1) :=
  zle (ZT.ofNat (scale s)*b)
    (ZT.ofNat (D*(two*r))*(ZT.ofNat (ap2 (sumF (s.signed.pos*w)) N (var 0))-ZT.ofNat U-ZT.ofNat V))

private theorem column_factor (M L : PTm 1) :
    column M L = mask*logNum (scalarAt M (var 1)) (scalarAt (fact L) (var 1)) (var 0) := by
  simp only [column,TerminalGainWeight.log,mask,scalarAt,fact,subst_ap2,PTm.subst_zero]

private theorem mask_le {n : ℕ} (i x : PTm n) {Δ : List (Fm PTm n)} :
    Δ ⊢[PRAAx] le (inst2 mask i x) one := by
  simp only [mask,inst2,FactorVector.subst_isP,Syn.subst_var,Matrix.cons_val_zero]
  ipra_cases (isP_01 i) as [hz,ho]
  · exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr ho.eqSymm (.eqRefl _) (le_refl _)

theorem loss (s : SourceData) (w : PTm 2) (M L N : PTm 1)
    (hw : Γ ⊢[PRAAx] supported s w M L N) :
    Γ ⊢[PRAAx] le (ap2 (sumF (s.signed.neg*w)) N (var 0))
      (ap2 (sumF (s.lossCost M (fact L))) N (var 0)) := by
  apply sum_le_params
  ipra_enter [hi]
  have sub := hw.andE₁.allOpen.wk.impE hi
  rw [column_factor,inst2_mul] at sub
  unfold SourceData.lossCost
  rw [inst2_mul,inst2_mul]
  exact mul_le_mul_left _ (le_trans sub (le_congr (.eqRefl _) (one_mul _)
    (mul_le_mul_right _ (mask_le _ _))))

theorem constant (s : SourceData) (N : PTm 1) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 s.divisor (var 0) (Syn.shift (var 0)) ≐ Syn.shift (scale s)) := by
  ipra_enter [_hi] using [scale,SourceData.subst_denominator]
  rw [s.divisor_at]
  have η : (fun _ : Fin 1 => (var 1 : PTm 2)) = fun i => var i.succ := by
    funext i; fin_cases i; rfl
  simp only [scalarAt,η]
  exact Prf.eqRefl _

theorem copied (s : SourceData) (w : PTm 2) (r N M L D U V : PTm 1) (b : ZT 1)
    (hF : Γ ⊢[PRAAx] le one s.baseLogDen)
    (hw : Γ ⊢[PRAAx] supported s w M L N)
    (cost : Γ ⊢[PRAAx] le (ap2 (sumF (s.lossCost M (fact L))) N (var 0)) U)
    (rounding : Γ ⊢[PRAAx] le (ap2 (sumF (s.divisor*w)) N (var 0)) V)
    (h : Γ ⊢[PRAAx] enough s w r N D U V b) :
    Γ ⊢[PRAAx] zle b (ZT.ofNat D*(weighted (copiesAt s r) (column M L)).sum N (var 0)) := by
  have pos : Γ ⊢[PRAAx] le one (scale s) := by
    have factPos := factorial_positive (Γ := Γ) s.far
    ipra_pos using [scale,denominator]
  have lower := from_column s.signed.pos s.signed.neg s.divisor w N (var 0)
    (D*(two*r)) (scale s) U V b pos (constant s N) (le_trans (loss s w M L N hw) cost) rounding h
  have repeatEq := repeated (Γ := Γ) s.rounded (column M L) (two*r) N (var 0)
  rw [at_variable] at repeatEq
  have actual : Γ ⊢[PRAAx] zle b (ZT.ofNat (D*(two*r))*(weighted s.rounded w).sum N (var 0)) := lower
  apply zle_of_comb (zsl actual) ?_ (nn_zsl actual)
  unfold copiesAt
  simp only [zsl_def,ZT.toZ_mul,ZT.toZ_eq repeatEq,ZT.toZ_eq hw.andE₂,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem price (z : Data) (s : SourceData) (w : PTm 2) (r N U V : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] z.guards) (h : Γ ⊢[PRAAx] le N z.cutoff)
    (hF : Γ ⊢[PRAAx] le one s.baseLogDen)
    (hw : Γ ⊢[PRAAx] supported s w (mesh s r N z.denominator) (length s r N z.denominator) N)
    (cost : Γ ⊢[PRAAx] le
      (ap2 (sumF (s.lossCost (mesh s r N z.denominator) (fact (length s r N z.denominator)))) N (var 0)) U)
    (rounding : Γ ⊢[PRAAx] le (ap2 (sumF (s.divisor*w)) N (var 0)) V)
    (gain : Γ ⊢[PRAAx] enough s w r N z.denominator U V
      (target z.power (length s r N z.denominator) one z.exponent b)) :
    Γ ⊢[PRAAx] (norm z s r N).price b :=
  z.price_of_gain_sum (copiesAt s r) N b guards h
    (copied s w r N _ _ _ U V _ hF hw cost rounding gain)

#print axioms loss
#print axioms copied
#print axioms price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain
