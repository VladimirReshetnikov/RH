import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationControl

/-! # Pointwise discrepancy bounds for sampled rotations

Each row compares the explicit translate VᵢA with the projected
row at its sampled index. The total scale can be chosen independently
of the number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum_monotone termwiseLE term subst_term)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData defect_at subst_defectData)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matSub subst_matSub
  matSub_congr_matEq)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq hsNormSq_congr_matEq)
open RationalSignedPairing (moved moved_at)
open RationalSumConstants (term_constant sum_constant)
open RationalSumLinearity (scaled_term sum_homogeneous)
open private natCode_wellFormed from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

variable {n : ℕ} {Γ : List (Fm PTm n)} {X F V : PTm 2} {G H M A s N J x α v D a : PTm n}

def rowCaps (X : PTm 2) (G H s N x D a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (multiply (natCode (Syn.shift D))
      (hsNormSq (Syn.shift G) (Syn.shift H) (inst2 X (var 0) (Syn.shift x))
        (Syn.shift s) (Syn.shift s))) (natCode (Syn.shift a)))

ipra_subst rowCaps [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,subst_natCode,
  subst_hsNormSq,subst_inst2]

theorem mass_of_rowCaps (h : Γ ⊢[PRAAx] rowCaps X G H s N x D a) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass X G H s N x)) (natCode (N*a)) := by
  have left := sum_homogeneous (Γ := Γ) diagSumBody N (natCode D) (cross X X G H s N x x)
  have right := (sum_constant (Γ := Γ) N (natCode a) (natCode_wellFormed a)).eqTrans
    ((multiply_commutative _ _).eqTrans (natCode_multiply _ _))
  refine rationalLE_congr left right (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE
  ipra_enter [hi] using [subst_term,subst_rationalLE,subst_natCode,subst_cross]
  rw [term_constant]
  refine rationalLE_congr (scaled_term _ _ _ _).eqSymm (.eqRefl _) ?_
  simp only [term,inst2_diagSumBody]
  exact rationalLE_congr (multiply_congr (.eqRefl _) (cross_at _ _ _ _ _ _ _ hi hi).eqSymm)
    (.eqRefl _) (h.allOpen.wk.impE hi)

def rowDiscrepancies (X F V : PTm 2) (G H M A s N J x α v D a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let j := inst2 F (var 0) (Syn.shift α)
    let t := Syn.shift s
    let Y := mix X (Syn.shift M) t (Syn.shift N) (Syn.shift x) j
    let Z := matMul (inst2 V (var 0) (Syn.shift v)) (Syn.shift A) t t t
    rationalLE (multiply (natCode (Syn.shift D))
      (hsNormSq (Syn.shift G) (Syn.shift H) (matSub Z Y t t) t t)) (natCode (Syn.shift a)))

ipra_subst rowDiscrepancies [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,
  subst_natCode,subst_hsNormSq,subst_matSub,subst_matMul,subst_mix,subst_inst2]

theorem discrepancyMass_of_rows
    (h : Γ ⊢[PRAAx] rowDiscrepancies X F V G H M A s N J x α v D a) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (discrepancyMass X F V G H M A s N J x α v))
      (natCode (J*a)) := by
  apply mass_of_rowCaps
  unfold rowCaps
  ipra_enter [hi] using [subst_rationalLE,subst_natCode,subst_multiply,subst_hsNormSq,
    subst_inst2,subst_defectData,subst_identityMat,subst_parameters]
  refine rationalLE_congr (multiply_congr (.eqRefl _) (hsNormSq_congr_matEq ?_)) (.eqRefl _)
    (h.allOpen.wk.impE hi)
  apply matEq_symm
  refine matEq_trans (matEq_of_eq (defect_at _ _ _ _ _ _ _ _ _)) ?_
  exact matSub_congr_matEq (matMul_congr_left _ _ _ _ (matMul_id_left _ _ _))
    (matEq_of_eq ((moved_at _ _ _ _ _).eqTrans (output_at _ _ _ _ _ _)))

#print axioms mass_of_rowCaps
#print axioms discrepancyMass_of_rows

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
