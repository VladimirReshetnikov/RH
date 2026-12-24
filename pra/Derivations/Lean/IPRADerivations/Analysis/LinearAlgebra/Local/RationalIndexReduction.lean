import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMultiple
import IPRADerivations.DiophantineNumberTheory.NormTransfer

/-! # Reducing a lattice index through multiplication matrices

For an integral square matrix L of absolute determinant t u, use the
computed short relation L Y = u X. Suppose applying a representation to
these columns gives matrices A, B with L B = u A. A nonzero determinant
of A within the box bound implies that the new index |det A|/t lies
between one and C. The cofactor of B is exactly u^(m−1). -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalShortMultiple

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.NormTransfer (transfer coprime_power)
open LeanProofs.IPRA.Foundations.IntegerRoot (root bounds)
open Products (fact)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralAdjugate (weight subst_weight)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L A B m t u C : PTm n}

def index (A m t : PTm n) := quo (weight A m) t

ipra_subst index [quo,subst_ap2,subst_weight]

theorem reduce_index (il : Γ ⊢[PRAAx] integerMatrix L m)
    (ia : Γ ⊢[PRAAx] integerMatrix A m) (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u) (hm : Γ ⊢[PRAAx] le one m)
    (det : Γ ⊢[PRAAx] weight L m ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (clean : Γ ⊢[PRAAx] gcd u (fact C) ≐ one)
    (rep : Γ ⊢[PRAAx] matEq (matMul L B m m m) (scaleMat (natCode u) A m m) m m)
    (live : Γ ⊢[PRAAx] le one (weight A m))
    (box : Γ ⊢[PRAAx] le (weight A m) (C*pw (root t m) m)) :
    let s := index A m t
    Γ ⊢[PRAAx] le one s ⋏ le s C ⋏ weight A m ≐ t*s ⋏
      weight B m ≐ s*pw u (pred m) ⋏ gcd s (pw u (pred m)) ≐ one := by
  intro s
  have eq := (congrMul det.eqSymm (.eqRefl (weight B m))).eqTrans (weight_product il ia ib rep)
  have h := transfer ht hu hm live box (bounds t hm).andE₁ cop eq
  ipra_rcases h as ⟨hs,small,a,b⟩
  exact .andI hs (.andI small (.andI a (.andI b (coprime_power (pred m) hs small clean))))

#print axioms reduce_index

end LeanProofs.IPRA.Analysis.RationalShortMultiple
