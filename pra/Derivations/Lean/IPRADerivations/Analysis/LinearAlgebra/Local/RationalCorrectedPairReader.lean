import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCorrectionReaders
import IPRADerivations.Algebra.FiniteAlgebra.TranslationPreimage

/-! # Correct a lift found by translating the projected pair of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (subst_orbitProduct)
open RationalStarAlgebraTraceForm (subst_algMul)

def correctedPair (p : OrderProgram) (S n : PTm 1) (R : TranslationTable)
    (F π Z K : PTm 2) : PTm 2 :=
  let a : PTm 2 := inst2 π (fstT (var 0)) (var 1)
  let b : PTm 2 := inst2 π (sndT (var 0)) (var 1)
  let W := inst2 Z (inst3 (R.preimage F) a b (var 1)) (var 1)
  correctionReader p S n K (fstT (var 0)) (sndT (var 0)) W

theorem correctedPair_at {Γ : List (Fm PTm 1)} (p : OrderProgram) (S n : PTm 1)
    (R : TranslationTable) (F π Z K : PTm 2) (η θ : PTm 1) :
    Γ ⊢[PRAAx] read (correctedPair p S n R F π Z K) (pairT η θ) ≐
      correctedUnit p S n K η θ (read Z (inst3 (R.preimage F) (read π η) (read π θ) (var 0))) := by
  have eval (A : PTm 2) : read A (pairT η θ) = Syn.subst ![pairT η θ,var 0] A := rfl
  unfold correctedPair
  rw [correctionReader_at]
  simp only [eval,subst_inst2,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [correctedUnit,unitRatio,TranslationTable.read]
  ipra_rw [fst_pair,snd_pair] using [subst_algMul,subst_unitInverse,subst_orbitProduct,
    subst_inst2,subst_inst3]

#print axioms correctedPair_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
