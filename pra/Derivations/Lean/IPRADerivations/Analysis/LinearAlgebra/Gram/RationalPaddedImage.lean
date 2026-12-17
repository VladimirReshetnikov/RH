import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedProjection

/-! # Integral coordinates on an image with a prescribed number of generators

Pad the section and the coordinates by zero whenever the available
width is at least the rank. This preserves the product of the two maps,
including at rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matAdd_congr_matEq matAdd_zero_right matMul_zero_right)
open RationalIntegralBlocks (integerRect subst_integerRect integer_zero integer_hcat integer_vcat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A b r m : PTm n}

def paddedSection (A b r m : PTm n) :=
  let q := rank A b r
  hcatMat (sectionOf A b r) (zeroMat r (monus m q)) r q (monus m q)

def paddedMap (A b r m : PTm n) :=
  let q := rank A b r
  vcatMat (map A b r) (zeroMat (monus m q) r) q (monus m q) r

private theorem pad {H P q a : PTm n} (dim : Γ ⊢[PRAAx] m ≐ q+a)
    (ih : Γ ⊢[PRAAx] integerRect H r q) (ip : Γ ⊢[PRAAx] integerRect P q r) :
    let L := hcatMat H (zeroMat r a) r q a
    let R := vcatMat P (zeroMat a r) q a r
    Γ ⊢[PRAAx] integerRect L r m ⋏ integerRect R m r ⋏
      matEq (matMul L R r m r) (matMul H P r q r) r r := by
  intro L R
  ipra_rw [dim] using [subst_integerRect,subst_matEq,subst_matMul]
  exact .andI (integer_hcat ih (integer_zero r a)) (.andI (integer_vcat ip (integer_zero a r))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_right _ _ _ _))
        (matAdd_zero_right _ _ _))))

theorem padded_image (size : Γ ⊢[PRAAx] le (rank A b r) m) :
    let L := paddedSection A b r m
    let R := paddedMap A b r m
    Γ ⊢[PRAAx] integerRect L r m ⋏ integerRect R m r ⋏
      matEq (matMul (matMul A L b r m) R b m r) A b r := by
  intro L R
  let q := rank A b r
  have data := selected (Γ := Γ) A b r
  have ext := pad (eq_add_of_le size) data.andE₂.andE₁ data.andE₁
  exact .andI ext.andE₁ (.andI ext.andE₂.andE₁
    (matEq_trans (matMul_assoc A L R b r m r)
      (matEq_trans (matMul_congr_right _ _ _ _ ext.andE₂.andE₂)
        (matEq_trans (matEq_symm (matMul_assoc A _ _ b r q r)) data.andE₂.andE₂.andE₂))))

section Generators

variable {F S T t d : PTm n}

/-- Choose generators before applying F, using the integral image section of FS. -/
def targetColumns (F S t d r m : PTm n) :=
  matMul S (paddedSection (matMul F S t d r) t r m) d r m

def realizesTarget (F S T t d r m : PTm n) :=
  le (rank (matMul F S t d r) t r) m ⋏
    matEq (matMul F (targetColumns F S t d r m) t d m) T t m

theorem target_expansion (ok : Γ ⊢[PRAAx] realizesTarget F S T t d r m) :
    let A := matMul F S t d r
    let L := paddedSection A t r m
    let R := paddedMap A t r m
    Γ ⊢[PRAAx] integerRect L r m ⋏ integerRect R m r ⋏
      matEq A (matMul T R t m r) t r := by
  intro A L R
  have data := padded_image ok.andE₁
  have eq := matEq_trans (matMul_assoc F S L t d r m) ok.andE₂
  exact .andI data.andE₁ (.andI data.andE₂.andE₁
    (matEq_trans (matEq_symm data.andE₂.andE₂) (matMul_congr_left R t m r eq)))

end Generators

#print axioms padded_image
#print axioms target_expansion

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
