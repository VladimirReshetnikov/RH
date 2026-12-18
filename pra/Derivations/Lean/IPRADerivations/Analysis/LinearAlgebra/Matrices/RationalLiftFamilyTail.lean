import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail

/-! # Support of the multipliers from integral ambient actions

A single local test of the scaled composite on the ambient space
suffices. One can also clear the projection and check the unscaled
operator separately. The rank test already follows from the energy
hypotheses used for the real-place estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralTerms)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right wellFormedRect_scaleMat)
open RationalLocalLattice (integral_scaled_restriction)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector subst_metricProjector)
open RationalPrimeValuation (integralFactors)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N u E : PTm n}

def action (L : Lift n) :=
  scaleMat L.M (matMul (metricProjector L.H L.V L.m L.k) L.U L.m L.m L.m) L.m L.m

theorem integral_action {L : Lift n} (hp : Γ ⊢[PRAAx] prime p)
    (proj : Γ ⊢[PRAAx] integralRect p
      (scaleMat L.M (metricProjector L.H L.V L.m L.k) L.m L.m) L.m L.m)
    (op : Γ ⊢[PRAAx] integralRect p L.U L.m L.m) :
    Γ ⊢[PRAAx] integralRect p L.action L.m L.m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (integralRect_matMul _ _ _ _ _ _ hp proj op)

theorem integral_factor {L : Lift n} (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns L.V L.m L.k)
    (act : Γ ⊢[PRAAx] integralRect p L.action L.m L.m) :
    Γ ⊢[PRAAx] integral p L.factor := by
  have e := matEq_trans (project (Γ := Γ) L.H L.V L.U L.m L.k)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
  exact integral_scaled_restriction hp hv e act

variable {L : Lift 2}

def ranks (L : Lift 2) (N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let l := L.atEntry (var 0) (Syn.shift u)
    fullColumns l.V l.m l.k)

def actions (L : Lift 2) (p N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let l := L.atEntry (var 0) (Syn.shift u)
    integralRect (Syn.shift p) l.action l.m l.m)

def tailTests (L : Lift 2) (N u E : PTm n) :=
  Fm.all (prime (var 0) ⟶ le (Syn.shift E) (var 0) ⟶ L.actions (var 0) (Syn.shift N) (Syn.shift u))

ipra_subst ranks [Syn.subst_shift,Syn.shift_subst,atEntry,subst_fullColumns,subst_inst2]
ipra_subst actions [Syn.subst_shift,Syn.shift_subst,action,atEntry,subst_integralRect,
  subst_scaleMat,subst_matMul,subst_metricProjector,subst_inst2]
ipra_subst tailTests [Syn.subst_shift,Syn.shift_subst,subst_prime,subst_actions]

theorem integral_terms (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] L.ranks N u)
    (h : Γ ⊢[PRAAx] L.actions p N u) :
    Γ ⊢[PRAAx] integralTerms L.factor p u N := by
  unfold integralTerms
  ipra_enter [hi] with [hp] using [subst_prime]
  rw [factor_at]
  exact integral_factor hp (hr.allOpen.wk.impE hi) (h.allOpen.wk.impE hi)

theorem integralFactors_of_rank (hr : Γ ⊢[PRAAx] L.ranks N u)
    (h : Γ ⊢[PRAAx] L.tailTests N u E) :
    Γ ⊢[PRAAx] integralFactors L.factor N u E := by
  unfold integralFactors
  ipra_enter [hp,he] with [hr] using [subst_ranks]
  exact integral_terms hp hr ((h.allOpen.wk.wk.impE hp).impE he)

theorem integralFactors_of_energy {x : PTm 2} {a b A : ZB} {D z : PTm n}
    (he : Γ ⊢[PRAAx] L.energies x a b A N u D z)
    (h : Γ ⊢[PRAAx] L.tailTests N u E) :
    Γ ⊢[PRAAx] integralFactors L.factor N u E := by
  refine integralFactors_of_rank ?_ h
  unfold ranks
  ipra_enter [hi]
  exact full_of_gram (he.allOpen.wk.impE hi).andE₂.andE₂.andE₁

#print axioms integral_action
#print axioms integral_factor
#print axioms integral_terms
#print axioms integralFactors_of_rank
#print axioms integralFactors_of_energy

end LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift
