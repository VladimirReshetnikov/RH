import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientReplacement

/-! # Power differences factor through the old quotient

If two operators differ by VQ, the differences of their powers
also factor through Q. The original section recovers the factor
by restriction, without a change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (matAdd subst_matAdd integralRect_matAdd)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T Q J W Z V r m : PTm n}

def quotientCorrection (A B J Q r m : PTm n) :=
  matAdd B (matMul (matSub (matMul A J r r m) (matMul B J r r m) r m) Q r m r) r r

ipra_subst quotientCorrection [subst_matAdd,subst_matMul,subst_matSub]

private theorem correction_step {A B : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (iv : Γ ⊢[PRAAx] integralRect p V r m)
    (ih : Γ ⊢[PRAAx] modAt p k A (quotientCorrection A B J Q r m) r r)
    (qb : Γ ⊢[PRAAx] modAt p k (matMul Q B m r r)
      (matMul (matMul (matMul Q B m r r) J m r m) Q m m r) m r) :
    let S := matAdd T (matMul V Q r m r) r r
    let X := matMul S A r r r
    Γ ⊢[PRAAx] modAt p k X (quotientCorrection X (matMul T B r r r) J Q r m) r r := by
  have iS := integralRect_matAdd _ _ _ _ _ hp it (integralRect_matMul _ _ _ _ _ _ hp iv iq)
  dsimp only [quotientCorrection] at ih ⊢
  refine of_equal hp ?_ (addAt hp (leftAt hp iS ih) (leftAt hp iv qb))
  ipra_mat_expr

theorem quotientCorrection.power (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (iv : Γ ⊢[PRAAx] integralRect p V r m)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r) :
    let A := power (matAdd T (matMul V Q r m r) r r) r i
    Γ ⊢[PRAAx] modAt p k A (quotientCorrection A (power T r i) J Q r m) r r := by
  dsimp only
  ipra_binduct i using [subst_modAt,subst_quotientCorrection,subst_power,subst_matAdd,subst_matMul]
  · ipra_rw* [power_zero] using [subst_modAt,subst_quotientCorrection]
    apply eqAt hp
    unfold quotientCorrection
    ipra_mat_expr
  ipra_step [ih] with [hp,it,iq,ij,iw,iv,sec,act] using [subst_prime,subst_integralRect,
    subst_modAt,subst_quotientCorrection,subst_power,subst_matAdd,subst_matMul,subst_identityMat]
  ipra_scope j _ _
  have link := quotient_powerAt j hp it iw act
  have c := quotient_compressAt hp ij (power_integral _ _ _ j hp iw) sec link
  ipra_rw* [power_succ] using [subst_modAt,subst_quotientCorrection]
  exact correction_step hp it iq iv ih (transAt hp link (symmAt hp (rightAt hp c iq)))

theorem replaceQuotient.powerAt (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r) :
    let A := power (replaceQuotient T Q J Z r m) r i
    Γ ⊢[PRAAx] modAt p k A (quotientCorrection A (power T r i) J Q r m) r r :=
  quotientCorrection.power i hp it iq ij iw (integralRect_matSub hp
    (integralRect_matMul _ _ _ _ _ _ hp ij iz) (integralRect_matMul _ _ _ _ _ _ hp it ij)) sec act

#print axioms quotientCorrection.power
#print axioms replaceQuotient.powerAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
