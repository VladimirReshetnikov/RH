import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRowSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowObservation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalRunningError

/-! # Accumulating the observation errors of the first block of real rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed)
open RationalRowObservation (read)
open RationalSignedInteger (natCode)
open RationalSignedTranspose (evenPrefix)
open RationalRowObservation (read_zero read_add subst_read)
open RationalSignedTranspose (prefix_zero subst_evenPrefix)
open RationalFiniteSum (running_error sum)

variable {M : PRAModel} {x : M.V} {U V : PTm 2} {S d G n q K h k Q c H : PTm 1}

private def prefixBody (G K d h k : PTm 1) : PTm 2 :=
  read (evenPrefix (inst1 G (var 1)) (inst1 d (var 1)) (var 0)) (inst1 K (var 1))
    (inst1 d (var 1)) (inst1 h (var 1)) (inst1 k (var 1))

private theorem prefix_at (G K d h k j : PTm 1) :
    inst2 (prefixBody G K d h k) j (var 0) = read (evenPrefix G d j) K d h k := by
  simp only [inst2,prefixBody,subst_read,subst_evenPrefix,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem PlaceRows.stacked.observation_bound
    (s : (PlaceRows.orbit U V S d).stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x) (hn : le one n ∈ theory M x)
    (hk : lt k h ∈ theory M x) (T : PTm 2) (X : PTm 1)
    (errors : ∀ j, lt j q ∈ theory M x →
      bounded (embed (subtract (multiply (natCode Q) (inst2 T j X))
        (multiply (natCode c) (RationalRowObservation.read (inst2 U j (var 0)) K d h k)))) H one ∈ theory M x) :
    bounded (embed (subtract (multiply (natCode Q) (sum T q X))
      (multiply (natCode c) (RationalRowObservation.read (evenPrefix G d q) K d h k)))) (q*H) one ∈ theory M x := by
  rw [← prefix_at G K d h k q]
  refine running_error T (prefixBody G K d h k) X (var 0) Q c H q
    (fun j => RationalRowObservation.read (inst2 U j (var 0)) K d h k) ?_ ?_ errors
  · simp only [prefix_at]
    ipra_derive [hk]
    exact read_zero K hk (prefix_zero G d)
  · intro j hj
    simp only [prefix_at]
    exact ipra_fact [hk,step := s.orbit_first dim hn hj] => read_add K hk step

#print axioms PlaceRows.stacked.observation_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
