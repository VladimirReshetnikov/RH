import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDirect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTermTag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIndicator

/-! Check each summand of the finite coefficient formula on admissible lists and on rejected indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

/-- Read the literal summand of coefficient at an original index. -/
def summand (b D d F R S X V W Λ j l i : PTm 1) :=
  let U := volume a.Q b a.m
  let y := inputs a.p a.r d U a.edges
  inst2 (allIndices y (termBody a b D d F R S X V W Λ j l)) i (pairT j (var 0))

theorem summand_at (b D d F R S X V W Λ j l L A B z k : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hz : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) z k)
    (h : Γ ⊢[PRAAx] couplingTotal a.p (chosenExponents a.edges A L) B L + k ≐ d) :
    let U := volume a.Q b a.m
    let i := tag a.r d U L (substitutedExponent A a.r L) (substitutedExponent B d L) z
    Γ ⊢[PRAAx] lt i (horizon a.r d U) ⋏ (summand a b D d F R S X V W Λ j l i ≐
      contribution a b D d F R S X V W Λ j l L A B z) := by
  intro U i
  have e := indicator_on a.p a.r d U a.edges L A B z k hp ha hz h
  have read := term_tag a b D d F R S X V W Λ j l L A B z k hp ha hz h
  exact .andI e.andE₁ ((direct_at a b D d F R S X V W Λ j l i).eqTrans
    ((congrMul e.andE₂ read).eqTrans (one_mul _)))

theorem summand_off (b D d F R S X V W Λ j l i : PTm 1)
    (h : let U := volume a.Q b a.m
         Γ ⊢[PRAAx] neg (valid a.p a.r d U a.edges (blocks a.r d U i) (labels a.r d U i)
           (powers a.r d U i) (letter d U i))) :
    Γ ⊢[PRAAx] summand a b D d F R S X V W Λ j l i ≐ zero :=
  (direct_at a b D d F R S X V W Λ j l i).eqTrans
    ((congrMul (indicator_off _ _ _ _ _ _ h) (.eqRefl _)).eqTrans (zero_mul _))

#print axioms summand_at
#print axioms summand_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
