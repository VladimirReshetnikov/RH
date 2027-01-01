import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedLabels

/-! # Conversion between flat coordinates and paired labels

For M square blocks of size R, the flat index and the pair of global
row and local column name the same cell. Both conversions are lookup
vectors. No condition is imposed on unused pair codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (dimension)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open GaussianFillingBlocks (groups groups_at)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open private pairedCell from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedLabels

variable {n : ℕ} {Γ : List (Fm PTm n)} {M R p i j : PTm n}

private def pairBlock : PTm 2 := table pairedCell (var 1) (var 1) (var 0 * var 1)

def pairedFromFlat (M R : PTm n) :=
  labelValues (groups M R) (sequence pairBlock M R) M

def flatFromPaired (M R : PTm n) :=
  pairedValues (coordinateMatrices (var 0) (groups M R) M zero) M R

ipra_subst [pairedFromFlat,flatFromPaired]

theorem pairedFromFlat_at (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry (groups M R) p)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry (groups M R) p))) :
    Γ ⊢[PRAAx] entry (pairedFromFlat M R) (coordinateIndex (groups M R) p i j) ≐
      pairT (p*R+i) j := by
  have e : Γ ⊢[PRAAx] entry (sequence pairBlock M R) p ≐ table pairedCell R R (p*R) := by
    ipra_seq hp [pairBlock,subst_table]
  have h := groups_at (Γ := Γ) R hp
  refine (labelValues_at _ hp hi hj).eqTrans ?_
  ipra_rw [e] using [subst_cell]
  ipra_table (lt_congr (.eqRefl _) h hi) (lt_congr (.eqRefl _) h hj) [pairedCell]

theorem flatFromPaired_at (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry (groups M R) p)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry (groups M R) p))) :
    Γ ⊢[PRAAx] entry (flatFromPaired M R) (pairT (p*R+i) j) ≐
      coordinateIndex (groups M R) p i j := by
  have h := groups_at R hp
  refine (pairedValues_at _ hp (lt_congr (.eqRefl _) h hi) (lt_congr (.eqRefl _) h hj)).eqTrans ?_
  simpa only [inst2,Syn.subst_var,Matrix.cons_val_zero] using
    read_coordinate (matrices_read (var 0) (groups M R) M zero) hp hi hj

#print axioms subst_pairedFromFlat
#print axioms subst_flatFromPaired
#print axioms pairedFromFlat_at
#print axioms flatFromPaired_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
