import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueMultiples
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Ideal membership and algebra products depend only on residues -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeMem_congr)
open RationalCoupled (algMul_comm)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_regular integer_add)
open RationalLatticeBox (rectKey rectKey_quotient rectKey_mul_left rectKey_congr)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A m X Y P Q : PTm n}

theorem member_of_residue (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m)
    (mem : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode m) e d one))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X)
    (ip : Γ ⊢[PRAAx] integerRect P d one)
    (eq : Γ ⊢[PRAAx] rectKey P d one m ≐ rectKey X d one m) :
    Γ ⊢[PRAAx] latticeMem A d P := by
  have c := ord.andE₁.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have diff := rectKey_quotient hm ip ix eq
  have ie := integer_scale m ord.andE₂.andE₂.andE₁
  have prod := integer_product ord.andE₂.andE₁ diff.andE₁ ie
  have hit := ideal_add a.andE₁ a.andE₂.andE₁ hd ix mx prod (ideal_left ord a diff.andE₁ ie mem)
  refine latticeMem_congr a.andE₁ a.andE₂.andE₁ hd (integer_add ix prod) ip ?_ hit
  have q := diff.andE₂
  ipra_alg_expr c with [q]
  linear_combination -q

theorem product_key_congr (ord : Γ ⊢[PRAAx] orderData E e d D) (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (iq : Γ ⊢[PRAAx] integerRect Q d one)
    (f : Γ ⊢[PRAAx] rectKey P d one m ≐ rectKey X d one m)
    (g : Γ ⊢[PRAAx] rectKey Q d one m ≐ rectKey Y d one m) :
    Γ ⊢[PRAAx] rectKey (algMul E d P Q) d one m ≐ rectKey (algMul E d X Y) d one m := by
  have c := ord.andE₁.andE₁
  have b := ord.andE₂.andE₁
  exact ipra_chain Prf.eqTrans [
    rectKey_mul_left hm (integer_regular b ip) iq iy g,
    rectKey_congr hm (integer_product b ip iy) (integer_product b iy ip) (algMul_comm c P Y),
    rectKey_mul_left hm (integer_regular b iy) ip ix f,
    rectKey_congr hm (integer_product b iy ix) (integer_product b ix iy) (algMul_comm c Y X)]

#print axioms member_of_residue
#print axioms product_key_congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
