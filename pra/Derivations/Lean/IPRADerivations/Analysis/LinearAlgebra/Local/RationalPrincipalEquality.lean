import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalMembership

/-! # Equality of nonzero principal ideals

Test the two inclusions on the two generators. In one direction
the integral quotient shows divisibility of norms. Equal norms
then force the quotient to be a unit, with an explicit inverse. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalStarAlgebraTraceForm (isRatAlg algMul subst_regRep)
open RationalMatrixAlgebra (matEq_trans matMul_congr_left)
open RationalStarAlgebraTraceForm (regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y V W : PTm n}

def samePrincipal (E d X Y : PTm n) :=
  principalMem E d X Y ⋏ principalMem E d Y X

ipra_subst samePrincipal [subst_principalMem]

theorem principal_norm_dvd (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nz : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] principalMem E d X Y) :
    Γ ⊢[PRAAx] dvd (norm E d X) (norm E d Y) := by
  have p := principal_quotient base ix nz iy h
  exact dvd_of_multiple ((norm_product alg base ix p.andE₁).eqTrans (norm_congr E p.andE₂)).eqSymm

theorem principal_norm_eq (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nz : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (ny : Γ ⊢[PRAAx] le one (norm E d Y)) (h : Γ ⊢[PRAAx] samePrincipal E d X Y) :
    Γ ⊢[PRAAx] norm E d X ≐ norm E d Y :=
  dvd_antisymm (principal_norm_dvd alg base ix nz iy h.andE₁)
    (principal_norm_dvd alg base iy ny ix h.andE₂)

theorem principal_unit (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nz : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] principalMem E d X Y) (same : Γ ⊢[PRAAx] norm E d X ≐ norm E d Y) :
    let v := principalQuotient E d X Y
    Γ ⊢[PRAAx] inversePair E e d v (unitInverse E e d v) ⋏ matEq (algMul E d X v) Y d one := by
  have p := principal_quotient base ix nz iy h
  have eq := ipra_chain [norm_product alg base ix p.andE₁, norm_congr E p.andE₂, ← same,
    ← Common.mul_one_right (norm E d X)]
  have unit := Common.mul_cancel_eq (Common.pos_of_one_le nz) eq
  exact .andI (inverse_of_norm base ie p.andE₁ unit) p.andE₂

theorem samePrincipal_of_unit (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nz : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hd : Γ ⊢[PRAAx] le one d) (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] samePrincipal E d X Y := by
  have same := (norm_associate alg base ie ix inv).eqSymm.eqTrans (norm_congr E eq)
  have ny := le_congr (.eqRefl _) same nz
  refine .andI (principal_of_product base ix nz iy hd inv.andE₁ eq)
    (principal_of_product base iy ny ix hd inv.andE₂.andE₁ ?_)
  exact matEq_trans (matMul_congr_left W d d one (regRep_congr_matEq (matEq_symm eq)))
    (associate_cancel alg X inv)

#print axioms subst_samePrincipal
#print axioms principal_norm_dvd
#print axioms principal_norm_eq
#print axioms principal_unit
#print axioms samePrincipal_of_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
