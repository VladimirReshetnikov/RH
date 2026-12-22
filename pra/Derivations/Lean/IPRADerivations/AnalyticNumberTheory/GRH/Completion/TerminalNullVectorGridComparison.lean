import IPRADerivations.Algebra.PolynomialWords.PowerGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetEstimate

/-! Compare two lists of natural coordinates in a model. Representatives
may be chosen modulo the target precision. Only their values at the
adaptive node need to agree at the higher working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

export LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
  (depth subst_depth depth_zero depth_lower depth_antitone lower
   monomial monomial_at value subst_value node subst_node separate_triangular separate)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open SpreadCodedPAdicIntegrality (sDivisible_mono)
open VectorJet (sourceColumn slotColumn project reverse_agreement nat_integral)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def comparison (Ω : Set (Fm PTm 1)) (p k P J : PTm 1) (L R : PTm 1 → PTm 1) : Prop :=
  ∃ (f g : PTm 2) (s t : PTm 1),
    (∀ j : PTm 1, lt j J ∈ Ω →
      (rem (L j) (pw p k) ≐ rem (inst2 f j s) (pw p k)) ∈ Ω ∧
      (rem (R j) (pw p k) ≐ rem (inst2 g j t) (pw p k)) ∈ Ω) ∧
    let z := node f g p k J s t
    (rem (value f J s z) (pw p (succ P)) ≐ rem (value g J t z) (pw p (succ P))) ∈ Ω

theorem compare_at (p k P J : PTm 1) (L R : PTm 1 → PTm 1)
    (hp : prime p ∈ theory M x) (limit : le (depth k J zero) (succ P) ∈ theory M x)
    (cmp : comparison (theory M x) p k P J L R) (j : PTm 1) (hj : lt j J ∈ theory M x) :
    agreesAt p k (natCode (L j)) (natCode (R j)) ∈ theory M x := by
  obtain ⟨f,g,s,t,reps,eq⟩ := cmp
  obtain ⟨hL,hR⟩ := reps j hj
  have ctx := prepend hp (prepend limit (prepend hj (prepend hL (prepend hR (prepend eq
    (by simp [Uses] : Uses (theory M x) []))))))
  apply close (maximal M x) ctx
  have pos := Common.pos_of_two_le (item ctx 0).andE₁
  have e := separate f g p k J s t j pos (item ctx 2) (lower pos (item ctx 1) (item ctx 5))
  have r := (item ctx 3).eqTrans (e.eqTrans (item ctx 4).eqSymm)
  exact agree_chain (item ctx 0) (reverse_agreement (item ctx 0) (agree_remainder _ _ _ (item ctx 0)))
    (agree_congr (natCode_congr r.eqSymm) (.eqRefl _) (agree_remainder _ _ _ (item ctx 0)))

#print axioms compare_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
