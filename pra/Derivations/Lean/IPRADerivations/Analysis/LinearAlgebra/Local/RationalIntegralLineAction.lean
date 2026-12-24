import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralLine
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Multiplying an integral line by a fixed integral column

Distributivity and compatibility with scalar multiplication give an
affine line with the origin and direction multiplied separately. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalAffineDeterminant (column regular_line)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalLocalInversion (scaleMat_mul_right)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matMul_congr_left)
open RationalMatrixDistributivity (matMul_add_left)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep subst_algMul)

theorem product_line {n : ℕ} {Γ : List (Fm PTm n)} {X P Q d i : PTm n} (E V : PTm n)
    (eq : Γ ⊢[PRAAx] matEq X (column P Q d i) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d X V) (column (algMul E d P V) (algMul E d Q V) d i) d one :=
  ipra_chain matEq_trans [
    matMul_congr_left V d d one (regular_line E i eq),
    matMul_add_left (regRep E d P) _ V d d one,
    matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_mul_right (natCode i) (regRep E d Q) V d d one)]

def productOn (E d V : PTm 1) (X : PTm 2) : PTm 2 :=
  let y := (var 1 : PTm 2)
  algMul (inst1 E y) (inst1 d y) X (inst1 V y)

theorem productOn_at (E d V : PTm 1) (X : PTm 2) (i : PTm 1) :
    inst2 (productOn E d V X) i (var 0) = algMul E d (inst2 X i (var 0)) V := by
  simp only [productOn,inst2,subst_algMul,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1} {V : PTm 1}

theorem IntegralLine.product (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x) (iv : integerRect V d one ∈ theory M x) :
    IntegralLine M x (productOn E d V X) (algMul E d P V) (algMul E d Q V) d N where
  origin := ipra_fact [base,p := line.origin,iv] => integer_product base p iv
  direction := ipra_fact [base,q := line.direction,iv] => integer_product base q iv
  integral i hi := by
    rw [productOn_at]
    exact ipra_fact [base,a := line.integral i hi,iv] => integer_product base a iv
  value i hi := by
    rw [productOn_at]
    exact ipra_fact [a := line.value i hi] => product_line E V a

#print axioms product_line
#print axioms productOn_at
#print axioms IntegralLine.product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
