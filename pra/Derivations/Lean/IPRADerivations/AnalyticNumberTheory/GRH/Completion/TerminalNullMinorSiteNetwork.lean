import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSum

/-! A live word straightens at any model point. To sum over all words
we also use the network validity supplied by a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory all_iff of_derivation)
open Primes (prime)
open TerminalFillingProductAction (subst_fillingValid)
open GaussianRationalHorner (qzero)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem valid_in_model (g : Generated M x) (ok : a.valid (theory M x)) :
    valid a.records a.Q ∈ theory M x := by
  rw [valid,all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_fillingValid,subst_diagram,subst_count,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro s hs
  exact of_derivation (ipra_uses [(ok s hs).1]) Prf.hyp0.andE₂.andE₁

theorem network_product (g : Generated M x) (ok : a.valid (theory M x)) (X Z : PTm 1) :
    (product X a.records Z a.Q ≐ sumWords X a.records Z a.Q) ∈ theory M x :=
  of_derivation (ipra_uses [valid_in_model a g ok]) (product_eq_sum _ _ _ _ Prf.hyp0)

theorem network_fits (X w : PTm 1)
    (live : neg (wordWeight X a.records a.Q a.fullBase w ≐ qzero) ∈ theory M x) :
    a.fullFits w ∈ theory M x :=
  of_derivation (ipra_uses [live]) (weight_fits _ _ _ _ _ Prf.hyp0)

theorem network_straightening (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (X H w : PTm 1)
    (live : neg (wordWeight X a.records a.Q a.fullBase w ≐ qzero) ∈ theory M x) :
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x :=
  a.whole_word hp ok H w (network_fits a X w live)

#print axioms valid_in_model
#print axioms network_product
#print axioms network_fits
#print axioms network_straightening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
