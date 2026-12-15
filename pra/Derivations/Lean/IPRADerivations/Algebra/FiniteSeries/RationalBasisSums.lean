import IPRADerivations.Algebra.FiniteAlgebra.RationalBasisExpansion
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseSum

/-! # Expanding a rational product as a sum of scaled basis actions

The equality holds for the packed vectors, so it can be used before
taking a trace, a coordinate, or a further product. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis
open RationalConvolutionLinear (scaleWeights subst_scaleWeights scale_weight_at)
open RationalFiniteFubini (row_sum_at)
open private rationalBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisActions : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let m := sndT a
  scaleWeights (entry (fstT b) (var 0))
    (rationalProduct (fstT a) m (rationalBasis m (var 0)) (sndT b)) m

def basisData (T m X Y : PTm n) := pairT (pairT T m) (pairT X Y)
ipra_subst basisData

theorem basis_action_at (T m X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 basisActions i (basisData T m X Y) ≐
      scaleWeights (entry X i) (rationalProduct T m (rationalBasis m i) Y) m := by
  have a := fst_pair (Γ := Γ) (pairT T m) (pairT X Y)
  have b := snd_pair (Γ := Γ) (pairT T m) (pairT X Y)
  ipra_congr (scaleWeights (entry (var 0) (var 1))
      (rationalProduct (var 2) (var 3) (rationalBasis (var 3) (var 1)) (var 4)) (var 3) : PTm 5)
    with [b.fstE,.eqRefl i,a.fstE,a.sndE,b.sndE]
    using [inst2,basisActions,basisData,subst_scaleWeights,subst_entry,subst_rationalProduct,subst_rationalBasis]

theorem product_basis_sum_at (T m X Y l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalProduct T m X Y) l ≐
      entry (coordinateSum basisActions m m (basisData T m X Y)) l := by
  refine (rational_product_at _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (coordinate_sum_at _ _ _ _ _ hl).eqSymm)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [hl] using [data,subst_basisData,subst_pairT]
  rw [← GaussianRationalFubini.column_body_at]
  refine (row_sum_at _ _ _ _).eqTrans ((product_row_basis _ _ _ _ _ _ hi hl).eqTrans ?_)
  exact (scale_weight_at _ _ _ _ hl).eqSymm.eqTrans
    (((sample_column_at _ _ _ _).eqTrans (entry_congr (basis_action_at _ _ _ _ _) (.eqRefl _))).eqSymm)

theorem product_basis_sum (T m X Y : PTm n) :
    Γ ⊢[PRAAx] rationalProduct T m X Y ≐ coordinateSum basisActions m m (basisData T m X Y) := by
  refine packed_vectors_eq_of_entries m _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_entry,subst_rationalProduct,subst_coordinateSum,subst_basisData]
  exact product_basis_sum_at _ _ _ _ _ hl

#print axioms basis_action_at
#print axioms product_basis_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
