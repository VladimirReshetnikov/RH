import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelChart

/-! # An integral section of the retained coordinates

Send (u,v) to (u,Nv,−v,0). This lands in the kernel of the cleared
negative row. Reading the unchanged coordinates and the negative of
the last plane input gives back (u,v), even for empty outer blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockPartitions (upper lower top bot split_rows subst_upper subst_lower)
open RationalBlockTriangular (matNeg matNeg_congr_matEq subst_matNeg matMul_vcat_left
  zeroMat subst_zeroMat matEq_vcatMat matMul_hcat_vcat matMul_zero_left matAdd_zero_left
  matAdd_congr_matEq matAdd_neg_cancel)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_vcat integer_hcat integer_identity integer_zero
  integer_neg subst_integerRect)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {g t h u : PTm n}

def middleSection (N k h : PTm n) :=
  let p := k+h
  let V := lower k h
  vcatMat (upper k h) (vcatMat (scaleMat (natCode N) V h p) (matNeg V h p) h h p) k (h+h) p

def insertPositive (N k h a : PTm n) :=
  vcatMat (middleSection N k h) (zeroMat a (k+h)) (k+(h+h)) a (k+h)

ipra_subst middleSection [subst_vcatMat,subst_scaleMat,subst_natCode,subst_matNeg,subst_upper,subst_lower]
ipra_subst insertPositive [subst_vcatMat,subst_zeroMat,subst_middleSection]

theorem insert_integral (N k h a : PTm n) :
    Γ ⊢[PRAAx] integerRect (insertPositive N k h a) (k+(h+h)+a) (k+h) := by
  have V := integer_hcat (integer_zero (Γ := Γ) h k) (integer_identity h)
  exact integer_vcat (integer_vcat (integer_hcat (integer_identity k) (integer_zero k h))
    (integer_vcat (integer_scale N V) (integer_neg V))) (integer_zero _ _)

theorem insert_dimensions (N : PTm n) (rank : Γ ⊢[PRAAx] le one g)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) :
    Γ ⊢[PRAAx] integerRect (insertPositive N (monus g one*h) h (t*h+t*h)) (u*h) (g*h) := by
  have eq : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le rank).eqTrans (add_comm _ _)
  have pos : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul eq (.eqRefl h)).eqTrans (by ipra_ring)
  have width : Γ ⊢[PRAAx] u*h ≐ monus g one*h+(h+h)+(t*h+t*h) :=
    (congrMul (dim.eqTrans (congrAdd (congrAdd eq (.eqRefl _)) (.eqRefl _))) (.eqRefl h)).eqTrans
      (by ipra_ring)
  ipra_rw [pos,width] using [subst_integerRect]
  exact insert_integral _ _ _ _

theorem keep_middle (N k h : PTm n) :
    let p := k+h
    Γ ⊢[PRAAx] matEq (matMul (keep k h) (middleSection N k h) p (k+(h+h)) p) (identityMat p) p p := by
  intro p
  let V := lower k h
  let A := scaleMat (natCode N) V h p
  let B := matNeg V h p
  let X := middleSection N k h
  have bottom := matEq_trans (matMul_assoc (Γ := Γ) (lower h h) (lower k (h+h)) X h (h+h) (k+(h+h)) p)
    (matEq_trans (matMul_congr_right _ _ _ _ (bot (upper k h) (vcatMat A B h h p) k (h+h) p))
      (bot A B h h p))
  have back := matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel (Γ := Γ) V h p))
  refine matEq_trans (matMul_vcat_left _ _ X k h (k+(h+h)) p)
    (matEq_trans (matEq_vcatMat (B' := V) (top _ _ k (h+h) p) ?_) ?_)
  · exact matEq_trans (matMul_neg_left _ X h (k+(h+h)) p) (matEq_trans (matNeg_congr_matEq bottom) back)
  exact matEq_symm (matEq_trans (split_rows (identityMat p) k h p)
    (matEq_vcatMat (matMul_id_right _ k p) (matMul_id_right _ h p)))

theorem retain_insert (N k h a : PTm n) :
    let p := k+h
    let d := k+(h+h)+a
    Γ ⊢[PRAAx] matEq (matMul (retain k h a) (insertPositive N k h a) p d p) (identityMat p) p p := by
  intro p d
  exact matEq_trans (matMul_assoc _ _ _ p (k+(h+h)) d p)
    (matEq_trans (matMul_congr_right _ _ _ _ (top _ _ (k+(h+h)) a p)) (keep_middle N k h))

theorem last_middle_zero (N k h : PTm n) :
    let b := k+(h+h)
    Γ ⊢[PRAAx] matEq (matMul (lastBlock N k h) (middleSection N k h) h b (k+h))
      (zeroMat h (k+h)) h (k+h) := by
  intro b
  let p := k+h
  let V := lower k h
  let A := scaleMat (natCode N) V h p
  let B := matNeg V h p
  let C := scaleMat (natCode N) (identityMat h) h h
  have neg := matEq_trans (matMul_neg_right (Γ := Γ) C V h h p)
    (matNeg_congr_matEq (matEq_trans (scaleMat_mul_right _ _ _ h h p)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left V h p))))
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ h k (h+h) p)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _) ?_) (matAdd_zero_left _ h p))
  exact matEq_trans (matMul_hcat_vcat _ _ A B h h h p)
    (matEq_trans (matAdd_congr_matEq (matMul_id_left A h p) neg) (matAdd_neg_cancel A h p))

#print axioms insert_dimensions
#print axioms retain_insert
#print axioms last_middle_zero

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
