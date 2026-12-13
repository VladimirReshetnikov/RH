import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSum

/-! Every word with a nonzero determinant coefficient has the straightening identity on the actual family network. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem valid_in_model (g : Generated M x) (ok : a.valid (theory M x)) :
    valid a.records a.Q ∈ theory M x := by
  rw [valid,all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_fillingValid,subst_diagram,subst_count,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro s hs
  have ctx := prepend (ok s hs).1 (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (item ctx 0).andE₂.andE₁

theorem network_product (g : Generated M x) (ok : a.valid (theory M x)) (X Z : PTm 1) :
    (product X a.records Z a.Q ≐ sumWords X a.records Z a.Q) ∈ theory M x := by
  have ctx := prepend (valid_in_model a g ok) (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (product_eq_sum _ _ _ _ (item ctx 0))

theorem network_fits (X w : PTm 1)
    (live : neg (wordWeight X a.records a.Q a.fullBase w ≐ qzero) ∈ theory M x) :
    a.fullFits w ∈ theory M x := by
  have ctx := prepend live (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (weight_fits _ _ _ _ _ (item ctx 0))

theorem network_straightening (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (X H w : PTm 1)
    (live : neg (wordWeight X a.records a.Q a.fullBase w ≐ qzero) ∈ theory M x) :
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x :=
  a.whole_word g hp ok H w (network_fits a X w live)

#print axioms valid_in_model
#print axioms network_product
#print axioms network_fits
#print axioms network_straightening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
