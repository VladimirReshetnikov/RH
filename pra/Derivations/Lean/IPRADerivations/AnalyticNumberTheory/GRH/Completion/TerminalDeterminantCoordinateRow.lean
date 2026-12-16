import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantMenu

/-! # A single row from the original columns

The price column already vanishes off the primes. At a prime use the
metric valuation and twice the valuation of the short row lattice.
This formula needs no local choices and does not evaluate a completed
minor. The schedule is still the one for the actual Gram determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open RationalPrimeValuation (value subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalLocalLattice (rowLatticeVal subst_rowLatticeVal hasFullColRank subst_hasFullColRank)
open RationalGramDefect (bestShift gramGain coordinate_gain identity_rows)
open RationalMatrixAlgebra (identityMat)
open RationalOrthogonalBasis (completeBasis completeBasisGain completeBasis_rank_eq_m)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {Γ : List (Fm PTm 1)}

def coordinateRow (z : SourceData) (H V m h r : PTm 1) : ZB :=
  let p : PTm 2 := var 0
  let y : PTm 2 := var 1
  let Z := scalarAt z.baseLogDen y
  let q := value p (determinant (scalarAt H y) (scalarAt m y))
  let w := rowLatticeVal p (scalarAt V y) (scalarAt m y) (scalarAt (h*r) y)
  let d := valuationFee (Z*Z) (fact (scalarAt z.far y)) (scalarAt h y) (scalarAt r y)
    (scalarAt z.lifts y) (inst2 (principal z) p y) (inst2 z.signed.neg p y)
    (q + ZT.ofNat two*w)
  ⟨d.pos,d.neg⟩

theorem coordinate_row_at (z : SourceData) (p H V m h r : PTm 1) :
    let Z := z.baseLogDen
    (coordinateRow z H V m h r).val p (var 0) =
      valuationFee (Z*Z) (fact z.far) h r z.lifts (inst2 (principal z) p (var 0))
        (inst2 z.signed.neg p (var 0)) (value p (determinant H m) +
          ZT.ofNat two*rowLatticeVal p V m (h*r)) := by
  intro Z
  unfold coordinateRow
  change ZT.subst ![p,var 0] (valuationFee _ _ _ _ _ _ _ _) = _
  simp only [Z,valuationFee,ZT.subst_sub,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,subst_value,
    subst_determinant,subst_rowLatticeVal,subst_inst2,subst_scalarAt,PTm.subst_mul,fact,
    subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,at_variable]

theorem coordinate_menu (z : SourceData) (p H V m h r : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric H m)
    (piv : Γ ⊢[PRAAx] positivePivots H m)
    (short : Γ ⊢[PRAAx] positivePivots (metricGram H V m (h*r)) (h*r)) :
    let u := h*r
    let B := completeBasis H V m u
    let c := completeBasisGain H V m u
    let I := identityMat m
    Γ ⊢[PRAAx] le (u+c) m ⋏ hasFullColRank p I m (u+c) ⋏
      zle (menuFee z p H B I m h r c (bestShift p I B m u c)) ((coordinateRow z H V m h r).val p (var 0)) := by
  intro u B c I
  have dim := (completeBasis_rank_eq_m H V m u sym piv short).andE₂.andE₁
  refine .andI (le_congr dim (.eqRefl _) (le_refl m)) (.andI ?_ ?_)
  · have rank : Γ ⊢[PRAAx] hasFullColRank p I m m := (identity_rows p m hp).andE₁
    ipra_rw [← dim] using [subst_hasFullColRank]
    exact rank
  have price : Γ ⊢[PRAAx] ZT.eq (value p (determinant H m)) (value p (determinant H (u+c))) := by
    ipra_rw [dim] using [ZT.subst_eq,subst_value,subst_determinant]
    exact ZT.derive rfl
  have gain := (coordinate_gain p H V m u hp sym piv short).andE₂
  rw [coordinate_row_at]
  unfold menuFee stackFee valuationFee
  unfold gramGain RationalLocalOptimalCarry.filteredStackGain at gain
  let W := z.baseLogDen*z.baseLogDen*fact z.far
  ipra_zle [W,I,B,c,u] 𝔞 (two*W) * zsl gain with -𝔞 W * ZT.toZ_eq price

#print axioms coordinate_menu

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
