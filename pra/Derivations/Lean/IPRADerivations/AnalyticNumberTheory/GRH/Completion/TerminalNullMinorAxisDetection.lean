import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisNetwork

/-! A nonzero product of the determinant substitutions gives a retained word for the actual network straightening. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)
open MinorSite (subst_diagram subst_count subst_radix subst_valid subst_value subst_programData)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_nonzero (T D Z Q : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (live : Γ ⊢[PRAAx] neg (directions T D Z Q ≐ qzero)) :
    Γ ⊢[PRAAx] neg (MinorSite.product (actions T D Q) D Z Q ≐ qzero) := by
  have e := directions_product T D Z Q h ok
  exact .impI (.impE live.wk (e.wk.eqTrans
    ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))

theorem direction_witness (T D Z Q : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (live : Γ ⊢[PRAAx] neg (directions T D Z Q ≐ qzero)) :
    let X := actions T D Q
    Γ ⊢[PRAAx] MinorSite.contributes X D Z Q (MinorSite.witness X D Z Q) :=
  MinorSite.witness_spec _ _ _ _ ok (product_nonzero _ _ _ _ h ok live)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem direction_straightening (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (T Z H : PTm 1)
    (h : setup T a.records a.Q ∈ theory M x)
    (live : neg (directions T a.records Z a.Q ≐ qzero) ∈ theory M x) :
    let w := MinorSite.witness (actions T a.records a.Q) a.records Z a.Q
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x := by
  have ctx := prepend live (prepend h (prepend (MinorSite.valid_in_model a g ok)
    (by simp [Uses] : Uses (theory M x) [])))
  exact MinorSite.detected_straightening a g hp ok (actions T a.records a.Q) Z H
    (close (maximal M x) ctx (product_nonzero _ _ _ _ (item ctx 1) (item ctx 2) (item ctx 0)))

#print axioms product_nonzero
#print axioms direction_witness
#print axioms direction_straightening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
