import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDigit

/-! Earlier radix words have a smaller local row somewhere. At the joint pivot, this is enough to kill the entire lifted product. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

variable (p F S H m J c U Y K A B E N r Q : PTm 1)
    (hp : prime p ∈ theory M x) (fit : le (pw p J * pw (pw p c) Q) F ∈ theory M x)
variable (P T D w v : PTm 1)
    (sites : ∀ s : PTm 1, lt s Q ∈ theory M x →
      tupleSite (theory M x) p F S H m J c U Y K A B E N r P T s (digit D w s) (digit D v s))

include hp fit sites

theorem tuple_delta (g : Generated M x) (hD : le one D ∈ theory M x)
    (hv : lt v (pw D Q) ∈ theory M x) (early : le w v ∈ theory M x) :
    lt (bandIndex p J c P Q) F ∈ theory M x ∧
    (entry (bandProduct p F S H T Q) (bandIndex p J c P Q) ≐ eqb w v) ∈ theory M x := by
  obtain ⟨hl,read⟩ := replayed_product g p F S H m J c U Y K A B E N r Q P T hp fit
    (fun s hs => tuple_site_realized (sites s hs))
  refine ⟨hl,?_⟩
  have use := ipra_uses [early]
  rcases of_derivation use (lt_or_eq_of_le (item use 0)) with gap|same
  · obtain ⟨s,hs,hlt⟩ := tuple_digit_witness D Q w v hD gap hv
    have z := tuple_scalar_gap p F S H m J c U Y K A B E N r Q hp fit P T D w v sites s hs hlt
    have ctx := ipra_uses [read, z, (show lt w v ∈ theory M x from gap)]
    exact of_derivation ctx ((item ctx 0).eqTrans
      ((congrAp2 remF (item ctx 1) (.eqRefl _)).eqTrans
        ((rem_zero _).eqTrans (eqb_of_ne (Common.ne_of_lt (item ctx 2))).eqSymm)))
  · have u := tuple_scalar_same p F S H m J c U Y K A B E N r Q hp fit P T D w v sites g same
    have ctx := ipra_uses [read, u, (show (w ≐ v) ∈ theory M x from same), hp]
    apply of_derivation ctx
    have hq : _ ⊢[PRAAx] le two (pw p (succ H)) :=
      le_trans (item ctx 3).andE₁ (le_base_pw (Common.one_le_succ _))
    have red := (div_mod_unique_at (Common.pos_of_one_le (le_trans Common.one_le_two hq))
      (show _ ⊢[PRAAx] one ≐ pw p (succ H)*zero+one by ipra_ring) hq).andE₂
    exact (item ctx 0).eqTrans ((congrAp2 remF (item ctx 1) (.eqRefl _)).eqTrans
      (red.eqTrans (eqb_of_eq (item ctx 2)).eqSymm))

#print axioms tuple_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
