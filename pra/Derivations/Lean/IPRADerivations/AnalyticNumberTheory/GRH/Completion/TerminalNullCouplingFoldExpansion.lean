import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPower

/-! Starting with an arbitrary sparse prefactor, append the powers of the polynomial list in order. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def prefactor : PTm 1 := fstT (sndT (var 0))

private def appendPower : PTm 3 :=
  let u := fstT (var 2)
  let x := sndT (sndT (var 2))
  let p := fstT (fstT u)
  let F := sndT (fstT u)
  let S := fstT (sndT u)
  let H := sndT (sndT u)
  product p F S H (var 1) (power p F S H (entry (sndT x) (var 0)) (pw p (entry (fstT x) (var 0))))

def blockExpansion (p F S H A J V m : PTm n) :=
  ap2 (rec2 prefactor appendPower) m (params p F S H A (pairT J V))
ipra_subst blockExpansion [subst_params]

theorem block_expansion_zero (p F S H A J V : PTm n) :
    Γ ⊢[PRAAx] blockExpansion p F S H A J V zero ≐ A := by
  refine (rec2_zero prefactor appendPower _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 prefactor (params p F S H A (pairT J V)) ≐ A
  ipra_eval [inst1,prefactor,params]

theorem block_expansion_succ (p F S H A J V i : PTm n) :
    Γ ⊢[PRAAx] blockExpansion p F S H A J V (succ i) ≐
      product p F S H (blockExpansion p F S H A J V i)
        (power p F S H (entry V i) (pw p (entry J i))) := by
  refine (rec2_succ prefactor appendPower i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 appendPower i (blockExpansion p F S H A J V i)
    (params p F S H A (pairT J V)) ≐ _
  ipra_eval [appendPower,params,subst_product,subst_power,subst_entry]

#print axioms block_expansion_zero
#print axioms block_expansion_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
