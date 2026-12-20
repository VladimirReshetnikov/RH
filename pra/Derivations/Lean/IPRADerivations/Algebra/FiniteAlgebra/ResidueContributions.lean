import IPRADerivations.Algebra.FiniteAlgebra.ResidueSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! A nonzero coordinate of a weighted vector sum has a nonzero summand
at the same residue precision. The index can be named by a term at the model point. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (dvd_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums
  (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (counterexample_iff)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedContribution (w f : PTm 2) (q x l i : PTm n) :=
  rem (inst2 w i x * entry (inst2 f i x) l) q
ipra_subst weightedContribution [subst_inst2,subst_entry]

theorem weighted_zero (w f : PTm 2) (q F N x l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l F)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      weightedContribution w f (Syn.shift q) (Syn.shift x) (Syn.shift l) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] entry (weightedVector w f q F N x) l ≐ zero := by
  refine (weighted_vector_at w f _ _ _ _ _ hl).eqTrans ?_
  have pos := Common.pos_of_one_le hq
  refine dvd_congr_left pos.eqSymm (dvd_sum (coordinateBody w f) ?_)
  ipra_enter [hi] with [pos] using [subst_pairT]
  exact dvd_congr_left pos (dvd_congr (coordinate_body_at w f _ _ _).eqSymm (hz.allOpen.wk.impE hi))

theorem live_contribution {M : PRAModel} {x : M.V} (w f : PTm 2) (q F N y l : PTm 1)
    (hq : le one q ∈ theory M x) (hl : lt l F ∈ theory M x)
    (live : (entry (weightedVector w f q F N y) l ≐ zero) ∉ theory M x) :
    ∃ j : PTm 1, lt j N ∈ theory M x ∧ (weightedContribution w f q y l j ≐ zero) ∉ theory M x := by
  let φ := weightedContribution w f (Syn.shift q) (Syn.shift y) (Syn.shift l) (var 0) ≐ zero
  have failed : Fm.all (lt (var 0) (Syn.shift N) ⟶ φ) ∉ theory M x := by
    intro h
    have use := ipra_uses [hq, hl, h]
    exact live (of_derivation use (weighted_zero w f q F N y l
      (item use 0) (item use 1) (item use 2)))
  simpa only [φ,Fm.subst_eq,subst_weightedContribution,PTm.subst_zero,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero] using (counterexample_iff M x φ trivial N).mp failed

#print axioms weighted_zero
#print axioms live_contribution

end LeanProofs.IPRA.Algebra.FiniteAlgebra
