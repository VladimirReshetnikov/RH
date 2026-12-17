import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorStar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimePower

/-! # Bounded dual frames for integral orders in tensor bases -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open RationalDeterminantOrder (dualWitness dual_congr dual_tensor subst_dualWitness
  powerForm powerFrame power_witness)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis subst_integerBasis integer_kron)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalStarAlgebraTraceForm (isCommRatAlg isStarAlg subst_isStarAlg
  basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b C D h k w X Y p q N M : PTm n}

/-- An integral basis with integral conjugation, a unimodular last pairing
and a bounded dual frame for its trace metric. -/
def boundedOrder (E a C h X p N : PTm n) :=
  le one h ⋏ isStarAlg E a C h ⋏ integerBasis E h ⋏ integerMatrix C h ⋏ unitTop E h ⋏
    dualWitness (basisTraceGram E C h) X h p N

ipra_subst boundedOrder [subst_isStarAlg,subst_integerBasis,subst_integerMatrix,subst_unitTop,
  subst_dualWitness,subst_basisTraceGram]

theorem tensor_order (s : Γ ⊢[PRAAx] boundedOrder E a C h X p N)
    (t : Γ ⊢[PRAAx] boundedOrder F b D k Y q M)
    (alg : Γ ⊢[PRAAx] isCommRatAlg (tensorBasis E F h k) w (h*k)) :
    Γ ⊢[PRAAx] boundedOrder (tensorBasis E F h k) w (matKron C D h h k k)
      (h*k) (matKron X Y p h q k) (p*q) (N*M) := by
  unfold boundedOrder at s t
  ipra_rcases s as ⟨hh,star₁,be,ic,top₁,dx⟩
  ipra_rcases t as ⟨hk,star₂,bf,ic',top₂,dy⟩
  have dual := dual_congr (matEq_symm (tensor_gram E F C D h k)) (dual_tensor dx dy)
  exact .andI (Common.one_le_mul h k hh hk) (.andI (tensor_star star₁ star₂ alg)
    (.andI (tensor_integral be bf) (.andI (integer_kron ic ic')
      (.andI (tensor_top hh hk top₁ top₂) dual))))

theorem power_order {e m : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one)
    (star : Γ ⊢[PRAAx] isStarAlg E a C (pw p e*m))
    (basis : Γ ⊢[PRAAx] integerBasis E (pw p e*m))
    (ic : Γ ⊢[PRAAx] integerMatrix C (pw p e*m))
    (powers : Γ ⊢[PRAAx] powerBasis E (pw p e*m))
    (trace : Γ ⊢[PRAAx] matEq (powerForm p m e) (basisTraceGram E C (pw p e*m)) (pw p e*m) (pw p e*m)) :
    Γ ⊢[PRAAx] boundedOrder E a C (pw p e*m) (powerFrame p m e) (pw p e*(m+one)) (pw p e*p) := by
  have hm : Γ ⊢[PRAAx] le one m := by ipra_le! with [hp,size]
  have hh := Common.one_le_mul _ m (pw_one_le (by ipra_le! with [hp] : Γ ⊢[PRAAx] le one p) e) hm
  exact .andI hh (.andI star (.andI basis (.andI ic (.andI (power_top powers hh)
    (dual_congr trace (power_witness e hp size))))))

#print axioms tensor_order
#print axioms power_order

end LeanProofs.IPRA.Analysis.RationalMetricGraph
