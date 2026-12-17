import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedHalves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderForm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDifferenceCongr

/-! # Restricting a repeated border to the two signed halves

The border contributes the final block on the first half and zero
to the mixed pairing. The ambient form is evaluated on the selected
columns, so their positions no longer occur in the resulting form. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (pairing_congr)
open RationalBlockMatrices (blockDiagMat hcatMat)
open RationalBlockPartitions (block_rows top)
open RationalBlockTriangular (zeroMat matNeg matAdd matMul_blockDiag_vcat matEq_vcatMat
  matMul_zero_right matMul_zero_left matAdd_congr_matEq matAdd_zero_right)
open RationalBorderedColumns (initial)
open RationalImageIntersection (directSum_pairing directSum_zero)
open RationalLocalExceptional (matMul_add_right matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (inclusion)
open RationalMetricPairing (pairing pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C W P X Y F B d p q j h r : PTm n}

def endBlock (C p q : PTm n) := blockDiagMat (zeroMat p p) C p q

def doubleBorder (C j h : PTm n) := endBlock (blockDiagMat C C h h) (j+j) (h+h)

theorem first_border (C h : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat C C h h) (initial h h) (h+h) h) C h h ⋏
      matEq (pairing (blockDiagMat C C h h) (initial h h) (inclusion h h) (h+h) h)
        (zeroMat h h) h h := by
  let D := blockDiagMat C C h h
  have tr := matMul_congr_left D h (h+h) (h+h) (initial_transpose (Γ := Γ) h h)
  have rows := matEq_trans tr (matEq_trans (matMul_congr_right _ _ _ _ (block_rows C C h h))
    (top _ _ h h (h+h)))
  have read := matEq_trans (matMul_congr_left (initial h h) h (h+h) h rows)
    (RationalBlockTriangular.matMul_hcat_vcat _ _ _ _ h h h h)
  have skip := matEq_trans (matMul_congr_left (inclusion h h) h (h+h) h rows)
    (RationalBlockTriangular.matMul_hcat_vcat _ _ _ _ h h h h)
  exact .andI (matEq_trans read (matEq_trans
    (matAdd_congr_matEq (matMul_id_right C h h) (matMul_zero_left _ _ _ _)) (matAdd_zero_right _ _ _)))
    (matEq_trans skip (matEq_trans
      (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matMul_zero_left _ _ _ _))
      (matAdd_zero_right _ _ _)))

private theorem null_form (A B p r : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (zeroMat p p) A B p r) (zeroMat r r) r r :=
  matEq_trans (matMul_congr_left B r p r (matMul_zero_right r p p (transpose A p r)))
    (matMul_zero_left _ _ _ _)

theorem signed_border (C j h : PTm n) :
    let m := j+j+(h+h)
    let H := doubleBorder C j h
    let X := firstHalf j h
    Γ ⊢[PRAAx] matEq (metricGram H X m (j+h)) (endBlock C j h) (j+h) (j+h) ⋏
      matEq (pairing H X (secondHalf j h) m (j+h)) (zeroMat (j+h) (j+h)) (j+h) (j+h) := by
  intro m H X
  let U := matNeg (initial j j) (j+j) j
  let V := matNeg (inclusion j j) (j+j) j
  have b := first_border (Γ := Γ) C h
  exact .andI (matEq_trans (directSum_pairing (null_form U U (j+j) j) b.andE₁)
    (matEq_symm (block_rows _ _ j h)))
    (matEq_trans (directSum_pairing (null_form U V (j+j) j) b.andE₂)
      (directSum_zero j h j h))

theorem select_border {S : PTm n}
    (front : Γ ⊢[PRAAx] matEq (matMul (hcatMat W P d p q) X d (p+q) r) F d r)
    (back : Γ ⊢[PRAAx] matEq (matMul (hcatMat W P d p q) Y d (p+q) r) B d r)
    (side : Γ ⊢[PRAAx] matEq (pairing (endBlock C p q) X Y (p+q) r) S r r) :
    Γ ⊢[PRAAx] matEq (pairing (bordered J C W P d p q) X Y (p+q) r)
      (matAdd (pairing J F B d r) S r r) r r := by
  let Z := hcatMat W P d p q
  let G := metricGram J Z d (p+q)
  have image := matEq_trans (pairing_isometry J G Z X Y d (p+q) r (matEq_refl G _ _))
    (pairing_congr (matEq_refl J d d) front back)
  have sum := matMul_add_right (Γ := Γ) (transpose X (p+q) r) G (endBlock C p q) r (p+q) (p+q)
  exact matEq_trans (matMul_congr_left Y _ _ _ sum) (matEq_trans
    (matMul_add_left _ _ Y r (p+q) r) (matAdd_congr_matEq image side))

#print axioms signed_border
#print axioms select_border

end LeanProofs.IPRA.Analysis.RationalBorderMetric
