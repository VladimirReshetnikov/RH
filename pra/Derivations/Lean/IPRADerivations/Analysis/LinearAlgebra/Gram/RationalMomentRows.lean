import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCalibration
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocations

/-! # Verify the matrix pair estimates once per table row

Evaluate the two indexed matrices at the output specified by the row.
Only mixed rows need a check at zero rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 13800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (mixedData sameData subst_mixedData subst_sameData)
open RationalMatrixFamilies (PairData)
open RationalMatrixFamilies.PairData (subst_matchesPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H P b W I L R k f M : PTm n}
variable {cfg : PTm 1} {out piece left right X : PTm 2}
variable {N u z s y : PTm n}

def sized (p : PairRow 2) (X out left right : PTm 2) (H s N u y P b W I R L k f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let r := p.read (var 0) (Syn.shift u)
    let atRow := fun e => inst2 e (var 0) (Syn.shift u)
    let term := fun e => inst2 X (atRow e) (pairT (atRow out) (Syn.shift y))
    r.k ≐ Syn.shift k ⋏ r.f ≐ Syn.shift f ⋏
    r.pairSize r.x.cut (Syn.shift H) (term left) (Syn.shift s) (Syn.shift P)
      (Syn.shift b) (Syn.shift W) (Syn.shift I) (Syn.shift R) (Syn.shift L) ⋏
    r.pairSize r.y.cut (Syn.shift H) (term right) (Syn.shift s) (Syn.shift P)
      (Syn.shift b) (Syn.shift W) (Syn.shift I) (Syn.shift R) (Syn.shift L))

def mixedFlags (p : PairRow 2) (N u M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let r := p.read (var 0) (Syn.shift u)
    r.M ≐ Syn.shift M ⋏ (r.rank ≐ zero ⟶ (r.x.cut.term ≐ zero ⋏ r.y.cut.term ≐ zero)))

theorem verify_mixed (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.mixedTable N u)
    (cfgEq : Γ ⊢[PRAAx] inst1 cfg u ≐
      mixedData b (k*f) M (W*I) (W*(pw M (k*f)*I)) (pw (pw b (num 5)) (k*f)))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (flags : Γ ⊢[PRAAx] p.mixedFlags N u M)
    (sizes : Γ ⊢[PRAAx] p.sized X out left right H s N u y P b W I R L k f) :
    Γ ⊢[PRAAx] (p.programs cfg out piece left right).mixed.verified X H s N P (pw b (k*f)) u y := by
  unfold PairData.verified
  ipra_enter [hw] with [h,cfgEq,even] using
    [subst_matchesPair,subst_mixedTable,subst_inst1,subst_inst2,subst_mixedData]
  have fields := flags.allOpen.wk.impE hw
  have row := sizes.allOpen.wk.impE hw
  exact p.mixed_calibrated (out := out) (piece := piece) (left := left) (right := right) h hw
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) cfgEq even row.andE₁ row.andE₂.andE₁
    fields.andE₁ fields.andE₂ row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂

theorem verify_diagonal (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.sameTable N u z)
    (cfgEq : Γ ⊢[PRAAx] inst1 cfg u ≐ sameData (pw z k) L (W*(R*(s*s))))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (sizes : Γ ⊢[PRAAx] p.sized X out left right H s N u y P b W I R L k f) :
    Γ ⊢[PRAAx] (p.programs cfg out piece left right).diagonal.verified X H s N P (pw b (k*f)) u y := by
  unfold PairData.verified
  ipra_enter [hw] with [h,cfgEq,even] using
    [subst_matchesPair,subst_sameTable,subst_inst1,subst_inst2,subst_sameData]
  have row := sizes.allOpen.wk.impE hw
  exact p.diagonal_calibrated (out := out) (piece := piece) (left := left) (right := right) h hw
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) cfgEq even row.andE₁ row.andE₂.andE₁
    row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂

#print axioms verify_mixed
#print axioms verify_diagonal

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
