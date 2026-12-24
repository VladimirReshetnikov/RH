import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReductionRelation

/-! # Norm relations with a discarded prime part

The equation AX = uY, with u a unit at q, transfers divisibility
from A to Y. Keep the factorization of the norm of Y into a
distinguished part t and a remaining factor h prime to q.
Multiplication requires no size bound on h. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right)
open RationalBoundedInputs (principalRelation)
open RationalIntegralBlocks (integerRect subst_integerRect integerBasis)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg subst_inRegAlg inRegAlg_mul algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q E e m A X Y t h u B Z W s k v : PTm n}

def normRelation (q E e m A X Y t h u : PTm n) :=
  inRegAlg E e m A ⋏ integerRect X m one ⋏ integerRect Y m one ⋏
    (norm E m Y ≐ t*h) ⋏ (gcd q h ≐ one) ⋏ (gcd q u ≐ one) ⋏
    matEq (matMul A X m m one) (scaleMat (natCode u) Y m one) m one

ipra_subst normRelation [subst_inRegAlg,subst_integerRect,subst_norm,↓Gcd.subst_gcd,
  subst_matEq,subst_matMul,subst_scaleMat,subst_natCode]

theorem normRelation_mul (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m)
    (a : Γ ⊢[PRAAx] normRelation q E e m A X Y t h u)
    (b : Γ ⊢[PRAAx] normRelation q E e m B Z W s k v) :
    Γ ⊢[PRAAx] normRelation q E e m (matMul A B m m m) (algMul E m X Z) (algMul E m Y W)
      (t*s) (h*k) (u*v) := by
  unfold normRelation at a b ⊢
  ipra_rcases a as ⟨ra,ix,iy,ny,ch,cu,ax⟩
  ipra_rcases b as ⟨rb,iz,iw,nw,ck,cv,bz⟩
  have eq := (norm_product alg.andE₁ base iy iw).eqSymm.eqTrans (congrMul ny nw)
  have order : Γ ⊢[PRAAx] t*h*(s*k) ≐ t*s*(h*k) := by ipra_ring
  exact ipra_and [inRegAlg_mul alg.andE₁ ra rb,integer_product base ix iz,integer_product base iy iw,
    eq.eqTrans order,coprime_mul_right ch ck,coprime_mul_right cu cv,multiply_relations alg ra rb ax bz]

theorem normRelation_principal (hq : Γ ⊢[PRAAx] prime q)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E e m) (base : Γ ⊢[PRAAx] integerBasis E m)
    (a : Γ ⊢[PRAAx] normRelation q E e m A X Y t h u)
    (b : Γ ⊢[PRAAx] normRelation q E e m B Z W s k v)
    (parts : Γ ⊢[PRAAx] t*s ≐ pw q m)
    (div : Γ ⊢[PRAAx] peDivRect q one (matMul A B m m m) m m) :
    Γ ⊢[PRAAx] principalRelation E m Y h W k (quotientColumn q (algMul E m Y W) m) q := by
  have rel := normRelation_mul alg base a b
  unfold normRelation at rel
  ipra_rcases rel as ⟨_reg,ix,iy,ny,ch,cu,eq⟩
  have sol := column_quotient hq base iy (relation_divisible hq cu ix div eq)
  have both := sol.andE₂.andE₁.eqSymm.eqTrans (ny.eqTrans (congrMul parts (.eqRefl _)))
  have pos := le_trans Common.one_le_two hq.andE₁
  have val := Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le pos m)) both
  unfold principalRelation
  exact ipra_and [sol.andE₁,val,pos,ch,sol.andE₂.andE₂]

#print axioms subst_normRelation
#print axioms normRelation_mul
#print axioms normRelation_principal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
