import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramDualTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleEarlierRank

/-! # Choose the preliminary grid from a bounded dual at a single root

A dual of the fixed polynomial block controls the rank and inverse
height simultaneously. Both mesh demands are computed before the
first reference table is sampled. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianGramEstimates (dualDemand dualDenominator dual_floor dual_transfer)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianScalarIdentityDeterminant (identityTable)
open TerminalCrossStack (stack)
open TerminalGeneratorFilling (filling rect at_cell subst_rect)
open TerminalLatticeSource (observed)
open TerminalReferenceGram (reference_shape)
open TerminalRowGramVariation (entriesBounded entriesClose rowClose)
open TerminalRowMinorGram (crossGram)
open TerminalTraceGram (Data)

private theorem close_to_block {n : ℕ} {Γ : List (Fm PTm n)} {P Y b m E B R : PTm n}
    (hr : Γ ⊢[PRAAx] le one R) (y : Γ ⊢[PRAAx] rect P Y b m E B R) :
    Γ ⊢[PRAAx] entriesClose Y P b m E R := by
  unfold entriesClose rowClose
  ipra_enter [hi,hj] with [hr,y] using [subst_rect,subst_cell]
  exact distance_symmetric _ _ _ _ hr (at_cell y hi hj).andE₁

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r K i X H v j : PTm 1)

def dualAccuracy :=
  dualDemand (a.rows*a.classes) a.columns H (errorAt a L K zero)

def dualHeight :=
  let b := a.rows*a.classes
  framePrice b a.columns (capAt a L K zero) (dualDenominator b a.columns H)

def dualResolution :=
  let E := errorAt a L K zero
  let B := capAt a L K zero
  inverseDemand a.columns (dualHeight a L K H) (a.rows*a.classes*(one*((E+E)*B+B*(E+E))))

def dualGrid :=
  sharedGrid a L (dualAccuracy a L K H) + sharedGrid a L (dualResolution a L K H)

def dualBlock :=
  let f := fixed a L r
  let z := entry (observed a.generator a.degree v) i
  stack false f.right f.entryDegree f.rowCount f.columnCount z

def dualTest :=
  let b := a.rows*a.classes
  le (dualAccuracy a L K H) v ⋏ entriesBounded X b a.columns H ⋏
    entryDistances (crossGram one X (dualBlock a L r i v) b a.columns zero)
      (identityTable a.columns) a.columns one (two*tolerance a.columns)

theorem earlier_of_dual (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hc : Γ ⊢[PRAAx] le one a.classes) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (test : Γ ⊢[PRAAx] dualTest a L r K i X H v)
    (hj : Γ ⊢[PRAAx] le (dualGrid a L K H) j) :
    Γ ⊢[PRAAx] earlierRank a L r K j i := by
  let b := a.rows*a.classes
  let Y := referenceAt a L r j i
  let R := dualAccuracy a L K H
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have read := shared_reading a L r K j v i R ha hb hx hr hf hi hR
    (le_trans (le_add_right _ _) hj) test.andE₁
  have near := dual_transfer test.andE₂.andE₁ test.andE₂.andE₂ (le_refl R) (close_to_block hR read)
  have low := dual_floor (Common.one_le_mul _ _ hb hc) test.andE₂.andE₁ near
  have high := height_from_determinant Y b a.columns _ _ (radius_of_rect _ _ _ _ _ _ _ read)
    low.andE₁ low.andE₂
  have s : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape Y b a.columns :=
    reference_shape _ _ _ _ _ _ _ _ _ _ _
  have bound : Γ ⊢[PRAAx] le (earlierDemand a L r K j i) (dualResolution a L K H) :=
    inverseDemand_mono _ _ high
  refine .andI (GaussianGramRank.rank_of_lower s low.andE₁ low.andE₂)
    (le_trans ?_ (le_trans (le_add_left _ _) hj))
  exact add_le_add₂ (mesh_mono _ _ _ (add_le_add₂ (le_refl _) bound)) bound

#print axioms earlier_of_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
