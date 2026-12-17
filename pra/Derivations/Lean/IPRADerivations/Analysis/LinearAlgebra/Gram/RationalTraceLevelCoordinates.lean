import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel

/-! # Integral coordinates for the level equation on the common kernel

The map to the generator coordinates factors through the last hyperbolic
row. Projecting the decomposition kills the original columns, leaving
the signed standard columns, whose expansion is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matAdd_zero_left)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_zero integer_identity
  subst_integerRect)
open RationalIntegralProjection (realizesTarget paddedMap target_expansion)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F G S W D Y K d j r m w b P N h g t : PTm n}

def generatorRows (F S D w d r m : PTm n) :=
  matMul (paddedMap (matMul F S w d r) w r m) D m r d

theorem read_generators
    (id : Γ ⊢[PRAAx] integerRect D r d)
    (target : Γ ⊢[PRAAx] realizesTarget F S Y w d r m)
    (map : Γ ⊢[PRAAx] matEq (matMul F E w d j) G w j)
    (gone : Γ ⊢[PRAAx] matEq (matMul F K w d b) (zeroMat w b) w b)
    (eq : Γ ⊢[PRAAx] matEq (matMul E (matMul W K j d b) d j b)
      (matAdd K (matMul S (matMul D K r d b) d r b) d b) d b) :
    let L := generatorRows F S D w d r m
    Γ ⊢[PRAAx] integerRect L m d ⋏
      matEq (matMul (matMul G W w j d) K w d b) (matMul (matMul Y L w m d) K w d b) w b := by
  intro L
  let R := paddedMap (matMul F S w d r) w r m
  let Z := matMul D K r d b
  have exp := target_expansion target
  refine .andI (integer_mul exp.andE₂.andE₁ id) ?_
  refine matEq_trans (matMul_assoc G W K w j d b) ?_
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm map))
    (matEq_trans (matMul_assoc F E _ w d j b) (matEq_trans (matMul_congr_right F w d b eq) ?_))
  refine matEq_trans (matMul_add_right F K _ w d b)
    (matEq_trans (matAdd_congr_matEq gone (matEq_symm (matMul_assoc F S Z w d r b)))
      (matEq_trans (matAdd_zero_left _ w b) ?_))
  refine matEq_trans (matMul_congr_left Z w r b exp.andE₂.andE₂)
    (matEq_trans (matMul_assoc Y R Z w m r b) ?_)
  exact matEq_trans (matMul_congr_right Y w m b (matEq_symm (matMul_assoc R D K m r d b)))
    (matEq_symm (matMul_assoc Y L K w m d b))

theorem level_coordinates (rank : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h))
    (hz : Γ ⊢[PRAAx] matEq (matMul (coordinates P N g t h).negPart K h d b) (zeroMat h b) h b)
    (hc : Γ ⊢[PRAAx] matEq (matMul (coordinates P N g t h).constraint K (t*h) d b)
      (zeroMat (t*h) b) (t*h) b)
    (gone : Γ ⊢[PRAAx] matEq (matMul F K (t*h) d b) (zeroMat (t*h) b) (t*h) b)
    (target : Γ ⊢[PRAAx] realizesTarget F (standardColumns (g*h) h (t*h) d) Y (t*h) d (t*h) m)
    (map : Γ ⊢[PRAAx] matEq (matMul F (insertPositive N (monus g one*h) h (t*h+t*h))
      (t*h) d (g*h)) G (t*h) (g*h)) :
    let r := t*h
    let W := retain (monus g one*h) h (r+r)
    let D := (coordinates P N g t h).dual
    let L := generatorRows F (standardColumns (g*h) h r d) D r d r m
    Γ ⊢[PRAAx] integerRect L m d ⋏
      matEq (matMul (matMul G W r (g*h) d) K r d b) (matMul (matMul Y L r m d) K r d b) r b := by
  intro r W D L
  have int : Γ ⊢[PRAAx] integerRect D r d := by
    ipra_rw [size] using [subst_integerRect]
    exact integer_mul (integer_hcat (integer_zero r r) (integer_identity r))
      (integer_hcat (integer_zero (r+r) (g*h+h)) (integer_identity (r+r)))
  exact read_generators int target map gone (kernel_decomposition rank hn size hz hc)

#print axioms read_generators
#print axioms level_coordinates

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
