import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Local packing commutes with rectangular transposition

The rational transpose copies each entry exactly, so the two residue
programs have the same input even for a nonintegral matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose_lookup)
open RationalPrimeDivisibility (subst_scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def adjoint (q m J H X : PTm n) := conjugate q m J H (transpose q m m X)

ipra_subst adjoint [subst_conjugate,subst_transpose]

theorem localPack_transpose (k m d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] localPack p k d m (GaussianRationalRowIndependence.transpose A m d) ≐
      transpose (pw p k) m d (localPack p k m d A) := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine ext h (localPack_lt _ _ _ _ hp) (transpose_lt _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [Fermat.subst_prime,subst_entry,subst_localPack,
    subst_transpose,GaussianRationalRowIndependence.subst_transpose,subst_ap2]
  refine (localPack_at _ _ hp hi hj).eqTrans
    (Prf.eqTrans ?_ ((transpose_at _ h hi hj).eqTrans (localPack_at _ _ hp hj hi)).eqSymm)
  ipra_rw [transpose_lookup _ _ _ _ _ hi hj] using [subst_scalarResidue]

#print axioms localPack_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
