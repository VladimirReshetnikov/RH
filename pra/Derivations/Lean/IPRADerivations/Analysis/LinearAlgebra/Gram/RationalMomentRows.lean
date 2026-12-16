import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCalibration
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocations

/-! # Verify the matrix pair estimates once per table row

Evaluate the two indexed matrices at the output specified by the row.
The mixed and diagonal masks use different rates. Check just the
corresponding norm inequality on each term, including at rank zero. -/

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

def onPair (p : PairRow 2) (X out left right : PTm 2) (N u y k f : PTm n)
    (test : PairRow (n+1) → PTm (n+1) → PTm (n+1) → Fm PTm (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let r := p.read (var 0) (Syn.shift u)
    let atRow := fun e => inst2 e (var 0) (Syn.shift u)
    let term := fun e => inst2 X (atRow e) (pairT (atRow out) (Syn.shift y))
    r.k ≐ Syn.shift k ⋏ r.f ≐ Syn.shift f ⋏
    test r (term left) (term right))

def mixedSizes (p : PairRow 2) (X out left right : PTm 2) (H s N u y P b W I M k f : PTm n) :=
  p.onPair X out left right N u y k f fun r A B =>
    r.M ≐ Syn.shift M ⋏
    r.mixedSize r.x.cut (Syn.shift H) A (Syn.shift s) (Syn.shift P)
      (Syn.shift b) (Syn.shift W) (Syn.shift I) ⋏
    r.mixedSize r.y.cut (Syn.shift H) B (Syn.shift s) (Syn.shift P)
      (Syn.shift b) (Syn.shift W) (Syn.shift I)

def diagonalSizes (p : PairRow 2) (X out left right : PTm 2) (H s N u y P b W R L k f : PTm n) :=
  p.onPair X out left right N u y k f fun r A B =>
    let t := pw (Syn.shift b) (r.k*r.f)
    let amount := Syn.shift W * (Syn.shift R * (Syn.shift s * Syn.shift s))
    r.localSize r.x.cut (Syn.shift H) A (Syn.shift s) (Syn.shift P) (Syn.shift L) t amount ⋏
    r.localSize r.y.cut (Syn.shift H) B (Syn.shift s) (Syn.shift P) (Syn.shift L) t amount

theorem verify_mixed (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.mixedTable N u)
    (cfgEq : Γ ⊢[PRAAx] inst1 cfg u ≐
      mixedData b (k*f) M (W*I) (W*(pw M (k*f)*I)) (pw (pw b (num 5)) (k*f)))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (sizes : Γ ⊢[PRAAx] p.mixedSizes X out left right H s N u y P b W I M k f) :
    Γ ⊢[PRAAx] (p.programs cfg out piece left right).mixed.verified X H s N P (pw b (k*f)) u y := by
  unfold PairData.verified
  ipra_enter [hw] with [h,cfgEq,even] using
    [subst_matchesPair,subst_mixedTable,subst_inst1,subst_inst2,subst_mixedData]
  have row := sizes.allOpen.wk.impE hw
  ipra_rcases row as ⟨hk,hf,hm,l,r⟩
  exact p.mixed_calibrated (out := out) (piece := piece) (left := left) (right := right) h hw
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) cfgEq even hk hf hm l r

theorem verify_diagonal (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.sameTable N u z)
    (cfgEq : Γ ⊢[PRAAx] inst1 cfg u ≐ sameData (pw z k) L (W*(R*(s*s))))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (sizes : Γ ⊢[PRAAx] p.diagonalSizes X out left right H s N u y P b W R L k f) :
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
