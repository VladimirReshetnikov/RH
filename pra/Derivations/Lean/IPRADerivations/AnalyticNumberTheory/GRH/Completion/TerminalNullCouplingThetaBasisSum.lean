import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumReading

/-! Reconstruct a normalized monic vector as a sum of its scaled basis vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open MonicBasis (unit_basis)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open HeckeColengthResidueVectorSumReading (residue_vector_sum_fold_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisSumBody : PTm 2 :=
  let q := fstT (var 1)
  let D := fstT (sndT (var 1))
  let A := sndT (sndT (var 1))
  scalarVector q D (entry A (var 0)) (MonicBasis.basis q D (var 0))

theorem basis_sum_at (q D A i : PTm n) :
    Γ ⊢[PRAAx] inst2 basisSumBody i (pairT q (pairT D A)) ≐
      scalarVector q D (entry A i) (MonicBasis.basis q D i) := by
  ipra_eval [basisSumBody,subst_scalarVector,subst_entry,MonicBasis.subst_basis]

private def residueBody : PTm 2 :=
  rem (entry (sndT (var 1)) (var 0)) (fstT (var 1))

private theorem residue_at (q A i : PTm n) :
    Γ ⊢[PRAAx] inst2 residueBody i (pairT q A) ≐ rem (entry A i) q := by
  ipra_eval [residueBody,subst_entry,rem]

private theorem row_read (q D A j i : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] inst2 (dB residueBody) i (pairT j (pairT q A)) ≐
      entry (inst2 basisSumBody i (pairT q (pairT D A))) j := by
  have e := (residue_word_vector_at q D (pw q i) j hj).eqTrans (power_digit q i j hq)
  refine Prf.eqTrans ?_ (entry_congr (basis_sum_at _ _ _ _).eqSymm (.eqRefl _))
  refine Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hj).eqSymm
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair,residue_at,e] using [subst_inst2]
  ipra_cases (eq_or_ne j i) as [yes,no]
  · ipra_rw [eqb_of_eq yes,one_mul,Common.mul_one_right]
  · ipra_rw [eqb_of_ne no,zero_mul,mul_zero,rem_zero]

theorem basis_sum (q D A : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] residueVectorSumFold basisSumBody q D D (pairT q (pairT D A)) ≐
      scalarVector q D one A := by
  let T := residueVectorSumFold basisSumBody q D D (pairT q (pairT D A))
  have norm : Γ ⊢[PRAAx] scalarVector q D one T ≐ T :=
    (one_vec _ _ _).eqTrans (LeanProofs.IPRA.Algebra.FiniteSeries.empty_add_fold
      basisSumBody q D D (pairT q (pairT D A)) (le_trans Common.one_le_two hq))
  refine norm.eqSymm.eqTrans ?_
  unfold T at *
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hq,norm] using [subst_residueVectorSumFold,subst_scalarVector,subst_entry]
  ipra_scope j sh Δ shifting [q,D,A]
  have pos := le_trans Common.one_le_two hq
  refine (entry_congr norm (.eqRefl _)).eqTrans ?_
  refine (residue_vector_sum_fold_at basisSumBody (dB residueBody) _ _ _ _
    (pairT j (pairT q' A')) j pos hj ?_).eqTrans ?_
  · ipra_enter [_hi] with [hq,hj] using [subst_inst2,subst_entry]
    exact row_read _ _ _ _ _ hq hj
  · have delta := LeanProofs.IPRA.sum_delta residueBody (x := pairT q' A') hj
    exact (congrAp2 remF (delta.eqTrans (residue_at _ _ _)) (.eqRefl _)).eqTrans
      ((rem_rem' _ (Common.pos_of_one_le pos)).eqTrans (project_at _ _ _ _ hj).eqSymm)

#print axioms basis_sum_at
#print axioms basis_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
