import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRecord

/-! Carry the selected occurrences from one power record to another.
No integrality premise is imposed on the input scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def replaySlots (D I : PTm 1) (Ω : Set (Fm PTm 1)) (P v : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j (powerLength v) ∈ Ω →
    outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
      a.forward a.inverse a.edges a.r a.Q D I
      (picked a.p (powerIndices v) (powerGrades v) j)
      (picked a.p (powerIndices v) (powerValues v) j)

theorem replay_reweight (D I P u v c : PTm 1) (h : (u ≐ reweight v c) ∈ theory M x)
    (rows : a.replaySlots D I (theory M x) P v) :
    a.replaySlots D I (theory M x) P u := by
  intro j hj
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend h (prepend hj nil)
  have e := reweight_slots u v c (item use 0)
  have hj' := close (maximal M x) use (lt_congr (.eqRefl _) e.andE₁ (item use 1))
  obtain ⟨l,b,z,C,k,t,y,hl,hb,hz,deg,hk,hy,grade,coord⟩ := rows j hj'
  have same := close (maximal M x) use (same_picks a.p u v j e)
  have eqs := prepend same (prepend grade (prepend coord nil))
  exact ⟨l,b,z,C,k,t,y,hl,hb,hz,deg,hk,hy,
    close (maximal M x) eqs ((item eqs 0).andE₁.eqTrans (item eqs 1)),
    close (maximal M x) eqs ((item eqs 0).andE₂.eqTrans (item eqs 2))⟩

theorem replay_empty (D I P u : PTm 1) (h : (u ≐ emptyPack) ∈ theory M x) :
    a.replaySlots D I (theory M x) P u := by
  intro j hj
  have use := prepend h (prepend hj (by simp [Uses] : Uses (theory M x) []))
  have z : [u ≐ emptyPack,lt j (powerLength u)] ⊢[PRAAx] powerLength u ≐ zero := by
    have z : [u ≐ emptyPack,lt j (powerLength u)] ⊢[PRAAx] u ≐ emptyPack := Prf.hyp0
    ipra_rw [z] using [subst_powerLength]
    exact pack_length _ _ _ _ _ _
  exact False.elim ((maximal M x).1 use (lt_zero_absurd _ (lt_congr (.eqRefl _) z (item use 1))))

#print axioms replay_reweight
#print axioms replay_empty

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
