import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceMultiply

/-! Every position of the folded product carries its own natural
factor. Their product scales the result in every coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAlgebra (product_fold_zero product_fold_succ)

open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorScales (f g w : PTm 2) (p F H x y z h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    scaledCoordinates (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift F)
      (inst2 w (var 0) (Syn.shift z)) (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
ipra_subst factorScales [Syn.subst_shift,Syn.shift_subst,subst_scaledCoordinates]

theorem initial (f : PTm 2) (p F S H x : PTm n) :
    Γ ⊢[PRAAx] liftedProduct f p F S H zero x ≐ unit (liftPacket p F S H) :=
  product_fold_zero _ _ _ _ _ _

theorem advance (f : PTm 2) (p F S H h x : PTm n) :
    Γ ⊢[PRAAx] liftedProduct f p F S H (succ h) x ≐
      liftMul p F S H (liftedProduct f p F S H h x) (inst2 f h x) :=
  product_fold_succ _ _ _ _ _ _ _

theorem from_scalar (q F c A B : PTm n)
    (e : Γ ⊢[PRAAx] B ≐ scalarVector q F c A) :
    Γ ⊢[PRAAx] scaledCoordinates q F c A B := by
  ipra_rw [e] using [subst_scaledCoordinates]
  exact scalar_vector_coordinates _ _ _ _

theorem to_scalar (q F c A B : PTm n) (shape : ∃ (f : PTm 2) (x : PTm n), B = sequence f F x)
    (h : Γ ⊢[PRAAx] scaledCoordinates q F c A B) :
    Γ ⊢[PRAAx] B ≐ scalarVector q F c A := by
  refine packed_vectors_eq_of_entries F _ _ shape ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [h] using [subst_entry,subst_scaledCoordinates,subst_scalarVector]
  exact (scale_entry _ _ _ _ _ _ h hl).eqTrans (scalar_vector_at _ _ _ _ _ hl).eqSymm

theorem lifted_to_scalar (p F S H c A B : PTm n)
    (shape : ∃ (f : PTm 2) (x : PTm n), B = sequence f (width (liftPacket p F S H)) x)
    (h : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F c A B) :
    Γ ⊢[PRAAx] B ≐ scalarVector (pw p (succ H)) F c A := by
  have e := (lift_fields (Γ := Γ) p F S H).andE₂
  ipra_rw [e.eqSymm] using [subst_scalarVector]
  refine to_scalar _ _ _ _ _ shape ?_
  ipra_rw [e] using [subst_scaledCoordinates]
  exact h

#print axioms from_scalar
#print axioms to_scalar
#print axioms lifted_to_scalar

#print axioms initial
#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
