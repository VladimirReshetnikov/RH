import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalEquality

/-! # Inclusion of nonzero principal ideals

Composing two integral quotients transports membership to the larger
ideal. Equality can therefore be checked on just the two generators. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq_symm matEq_trans matMul_congr_left)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (isRatAlg algCoords_regRep regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y Z : PTm n}

theorem principal_refl (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] principalMem E d X X :=
  principal_of_product base ix nx ix hd ie (algCoords_regRep E e d X alg)

theorem principal_trans (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ny : Γ ⊢[PRAAx] le one (norm E d Y))
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hd : Γ ⊢[PRAAx] le one d)
    (xy : Γ ⊢[PRAAx] principalMem E d X Y) (yz : Γ ⊢[PRAAx] principalMem E d Y Z) :
    Γ ⊢[PRAAx] principalMem E d X Z := by
  have p := principal_quotient base ix nx iy xy
  have q := principal_quotient base iy ny iz yz
  refine principal_of_product base ix nx iz hd (integer_product base p.andE₁ q.andE₁) ?_
  let V := principalQuotient E d X Y
  let W := principalQuotient E d Y Z
  exact ipra_chain matEq_trans [
    matEq_symm (algMul_assoc alg X V W),
    matMul_congr_left W d d one (regRep_congr_matEq (E := E) p.andE₂),
    q.andE₂]

theorem principal_mem_iff (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ny : Γ ⊢[PRAAx] le one (norm E d Y))
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hd : Γ ⊢[PRAAx] le one d)
    (same : Γ ⊢[PRAAx] samePrincipal E d X Y) :
    Γ ⊢[PRAAx] Fm.iff (principalMem E d X Z) (principalMem E d Y Z) :=
  Prf.iffI
    (.impI (principal_trans alg.wk base.wk iy.wk ny.wk ix.wk nx.wk iz.wk hd.wk
      same.andE₂.wk Prf.hyp0))
    (.impI (principal_trans alg.wk base.wk ix.wk nx.wk iy.wk ny.wk iz.wk hd.wk
      same.andE₁.wk Prf.hyp0))

theorem samePrincipal_of_tests (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ny : Γ ⊢[PRAAx] le one (norm E d Y))
    (hd : Γ ⊢[PRAAx] le one d)
    (atX : Γ ⊢[PRAAx] Fm.iff (principalMem E d X X) (principalMem E d Y X))
    (atY : Γ ⊢[PRAAx] Fm.iff (principalMem E d X Y) (principalMem E d Y Y)) :
    Γ ⊢[PRAAx] samePrincipal E d X Y :=
  .andI (atY.iffMpr (principal_refl alg ie base iy ny hd))
    (atX.iffMp (principal_refl alg ie base ix nx hd))

#print axioms principal_refl
#print axioms principal_trans
#print axioms principal_mem_iff
#print axioms samePrincipal_of_tests

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
