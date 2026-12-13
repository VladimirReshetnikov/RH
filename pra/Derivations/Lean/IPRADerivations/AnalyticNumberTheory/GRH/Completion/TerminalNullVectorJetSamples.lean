import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetMask

/-! Project the retained vector only after multiplication by the common factor and the complete product of site values. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalHorner (qzero subst_qzero)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readVector (V : PTm 2) (l : PTm 1) : PTm 2 :=
  natCode (entry V (inst1 l (var 1)))

def project (B : PTm 3) (l : PTm 1) : PTm 3 :=
  natCode (entry B (inst1 l (var 2)))

theorem read_vector_at (V : PTm 2) (l : PTm 1) (i x : PTm n) :
    inst2 (readVector V l) i x = natCode (entry (inst2 V i x) (inst1 l x)) := by
  simp only [readVector,inst2,subst_natCode,subst_entry,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem project_at (B : PTm 3) (l : PTm 1) (i j x : PTm n) :
    inst3 (project B l) i j x = natCode (entry (inst3 B i j x) (inst1 l x)) := by
  simp only [project,inst3,subst_natCode,subst_entry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

variable (a : FamilyNetwork 1)

def samples (H b : PTm 1) : PTm 2 :=
  let z := var 1
  let value := liftedProduct (a.scanRetained H) (inst1 a.p z) (inst1 a.degree z) (inst1 a.S z)
    (inst1 H z) (inst1 a.Q z) (pairT (var 0) z)
  let out := liftMul (inst1 a.p z) (inst1 a.degree z) (inst1 a.S z) (inst1 H z)
    (inst1 (a.commonFactor H b) z) value
  let bad := firstRejected (inst1 a.Q z) (inst1 a.fullBase z) (inst1 a.records z) (var 0)
  filtered bad (inst1 a.Q z) out (inst1 a.degree z)

theorem samples_at (H b v : PTm 1) :
    inst2 (samples a H b) v (var 0) =
      filtered (firstRejected a.Q a.fullBase a.records v) a.Q
        (liftMul a.p a.degree a.S H (a.commonFactor H b)
          (liftedProduct (a.scanRetained H) a.p a.degree a.S H a.Q (pairT v (var 0)))) a.degree := by
  simp only [samples,inst2,subst_firstRejected,subst_filtered,subst_liftMul,subst_liftedProduct,
    subst_pairT,subst_inst1,slot_inst,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem samples_read {Δ : List (Fm PTm 1)} (P b l v : PTm 1) (hl : Δ ⊢[PRAAx] lt l a.degree) :
    Δ ⊢[PRAAx] inst2 (a.retainedScalar P b l) v (var 0) ≐
      natCode (entry (inst2 (samples a (succ P) b) v (var 0)) l) := by
  have e : inst2 (a.retainedScalar P b l) v (var 0) =
      fstT (inst2 (a.maskedRetained (succ P) b l) v (var 0)) := by
    simp only [FamilyNetwork.retainedScalar,inst2,subst_fstT]
  rw [e,a.masked_retained_at,samples_at]
  exact filtered_at _ _ _ _ _ hl

#print axioms read_vector_at
#print axioms project_at
#print axioms samples_at
#print axioms samples_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
