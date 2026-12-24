import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderGenerators

/-! # Inclusion of the stabilizer in that of the transported ideal class

Transfer the generator tests to the bounded representative of
G B and apply the exact membership test for its stabilizer. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalLatticeBox (integer_column)
open RationalStarAlgebraTraceForm (subst_colOfMat)
open RationalCosetCode (latticeMem subst_latticeMem columnsIn subst_columnsIn)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U B m j k : PTm n}

theorem over_inclusion (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one))
    (b : Γ ⊢[PRAAx] fullIdeal (overTable E (stage E A d C d) d C) B d) :
    let G := stage E A d C d
    let j := classIndex E e d D (matMul G B d d d)
    Γ ⊢[PRAAx] columnsIn (stage E (classBasis d D j) d C d) G d d := by
  have g := over_ideal ord a hc unit b
  ipra_rcases class_list ord g as ⟨_,hit,_⟩
  have rep := (class_entry ord hit).andE₂.andE₁
  dsimp only
  unfold columnsIn
  ipra_enter [hj] with [ord,a,hc,unit,b,g,rep] using [subst_orderData,subst_fullIdeal,
    subst_latticeMem,subst_scaleMat,subst_natCode,subst_overTable,subst_stage,subst_matMul,
    subst_colOfMat,subst_classBasis,subst_classIndex]
  have i := integer_column (stage_full ord a hc (le_refl _)).andE₁ hj
  exact (stabilizer_membership ord rep hc i).iffMpr
    ((stabilizer_class ord g i hc).iffMp (over_generator ord a hc unit b hj))

#print axioms over_inclusion

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
