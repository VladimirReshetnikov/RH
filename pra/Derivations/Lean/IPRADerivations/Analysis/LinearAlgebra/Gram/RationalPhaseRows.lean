import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseWeightedMoves

/-! # Read the dimensions of a weighted phase sum from the output

The number of sample points, row dimension, half-period and matrix
width may vary with the output. The number of original terms need
not be encoded in the sample parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalMatrixFamilies
open RationalMatrixAlgebra (matEq_of_eq subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L B H M : PTm 2} {J b d m z : PTm n}

def weightedSamples (length dimension halfPeriod width weight metric left right : PTm 2) : PTm 2 :=
  let w := var 1
  let read := fun F : PTm 2 => inst2 F zero w
  let m := read width
  let x := data (read dimension) (read halfPeriod) m w
  let G := products metric left right
  inst2 (rowTotals (distributed weight G)) (var 0) (totalsData (read length) m (weightsData m w x))

theorem weighted_rows (W G X Y : PTm 2) (I : PTm n)
    (len : Γ ⊢[PRAAx] inst2 L zero z ≐ J) (dim : Γ ⊢[PRAAx] inst2 B zero z ≐ b)
    (half : Γ ⊢[PRAAx] inst2 H zero z ≐ d) (hm : Γ ⊢[PRAAx] inst2 M zero z ≐ m) :
    Γ ⊢[PRAAx] agrees (weightedSamples L B H M W G X Y)
      (rowTotals (distributed W (products G X Y))) I z
      (totalsData J m (weightsData m z (data b d m z))) m := by
  unfold agrees
  ipra_enter [_hk] with [len,dim,half,hm] using [subst_inst2,subst_matEq,
    subst_totalsData,subst_weightsData,subst_data]
  apply matEq_of_eq
  change _ ⊢[PRAAx] Syn.subst ![var 0,Syn.shift z] (weightedSamples L B H M W G X Y) ≐ _
  simp only [weightedSamples,subst_inst2,subst_totalsData,subst_weightsData,subst_data,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero,Syn.shift]
  ipra_rw [hm,len,dim,half]
    using [subst_inst2,subst_totalsData,subst_weightsData,subst_data]

#print axioms weighted_rows

end LeanProofs.IPRA.Analysis.RationalNegacyclic
