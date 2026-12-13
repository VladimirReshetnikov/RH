import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetFees

/-! Account for every selected entry and determinant within one
site. Repeated labels are charged with multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open GaussianScalarDeterminant (scalarDet)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (weightProduct factorAt factorProduct)
open GaussianRationalFiniteProduct (product_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def columnData (p G C t W s v : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  priced p (scalarDet (cell G s (sndT v)) (sndT v)) (cell t s (sndT v)) ∈ Ω ∧
  ∀ i : PTm 1, lt i (sndT v) ∈ Ω →
    priced p (cell (entry C s) (sndT v) (entry (fstT v) i))
      (cell (entry W s) (sndT v) (entry (fstT v) i)) ∈ Ω

theorem column_price (g : Generated M x) (p G C t W s v : PTm 1)
    (hp : prime p ∈ theory M x) (h : columnData p G C t W s v (theory M x)) :
    priced p (factorAt G C s v) (cell t s (sndT v) + boxCharge (entry W s) v) ∈ theory M x := by
  have w : priced p (weightProduct (entry C s) v) (boxCharge (entry W s) v) ∈ theory M x := by
    unfold weightProduct boxCharge
    refine product_in_model g MinorSubst.weightBody MinorSubst.weightBody p (sndT v) (pairT (entry C s) v)
      (pairT (entry W s) v) hp ?_
    intro i hi
    have ctx := prepend (h.2 i hi) (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (priced_congr (MinorSubst.weight_at (entry C s) v i)
      (MinorSubst.weight_at (entry W s) v i) (item ctx 0))
  have ctx := prepend hp (prepend h.1 (prepend w (by simp [Uses] : Uses (theory M x) [])))
  unfold factorAt
  exact close (maximal M x) ctx (priced_mul (item ctx 0) (show _ ⊢[PRAAx] GaussianRationalHorner.canonical (weightProduct (entry C s) v) from
      product_canonical MinorSubst.weightBody (sndT v) (pairT (entry C s) v))
    (item ctx 1) (item ctx 2))

theorem site_price (g : Generated M x) (p G C t W s V r : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ j : PTm 1, lt j r ∈ theory M x → columnData p G C t W s (entry V j) (theory M x)) :
    priced p (factorProduct G C (MinorSource.repeatSite s r) V r)
      (localSum detBody (entry t s) V r + localSum chargeBody (entry W s) V r) ∈ theory M x := by
  unfold factorProduct localSum
  refine split_in_model g MinorSubst.factorBody detBody chargeBody p r
    (MinorSubst.actionData zero zero G C zero (MinorSource.repeatSite s r) V)
    (pairT (entry t s) V) (pairT (entry W s) V) hp ?_
  intro j hj
  have ctx := prepend hj (prepend (column_price g p G C t W s _ hp (h j hj))
    (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (priced_congr (Blend.repeated_factor G C s V r j (item ctx 0))
    (congrAdd (determinant_at (entry t s) V j) (charge_at (entry W s) V j)) (item ctx 1))

#print axioms column_price
#print axioms site_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
