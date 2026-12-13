import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetOrdinal

/-! Sum the mixed contribution at a fixed height. Heights outside
the layout are permitted if all corresponding exponents vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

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
open TerminalRateAccount (prepend)
local notation "ctx" => TerminalRateAccount.item

open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private priceBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice
open TerminalNullChoice (marked neighborCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem swap_last (u v w z : PTm n) :
    Γ ⊢[PRAAx] u + v * w * z ≐ u + v * (z * w) := by ipra_ring

variable {M : PRAModel} {v : M.V} (a : FamilyNetwork 1)

def placed (b C N : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ h : PTm 1, lt h N ∈ Ω → ∀ k : PTm 1, lt k (succ h) ∈ Ω →
    lt (succ h) b ∈ Ω ∨ (entry (entry C (succ h)) k ≐ zero) ∈ Ω

def heightData (s t C i : PTm 1) :=
  sourceHeightData a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts a.forward
    a.inverse a.edges a.r s t C i zero

def chargeData (s t C i : PTm 1) :=
  sourceChargeData C (entry a.marks s) (entry a.marks t) i

theorem height_bound (gen : Generated M v) (b D I s t C i h : PTm 1)
    (hb : le b a.N ∈ theory M v) (hs : lt s a.Q ∈ theory M v)
    (hi : lt i b ∈ theory M v) (hh : lt h a.N ∈ theory M v)
    (hm : le (marked (entry a.marks t)) (marked (entry (opposite a) s)) ∈ theory M v)
    (active : placed b C a.N (theory M v)) :
    le (I * inst2 sourceHeightBody h (heightData a s t C i) +
        (pw a.p a.J * D) * inst2 sourceChargeBody h (chargeData a s t C i))
      (TerminalJetChain.charge (common a b D I)
        (inst2 patternBody h (patternData a.Q b s i C)) (slotCount a.Q b)) ∈ theory M v := by
  let H := extra a s t h i
  let A := entry C (succ h)
  let X := pairT A (pairT (word a s h) (zero * H))
  have d := cross_bound gen fibreBody priceBody degreeBody (slotCount a.Q b) (common a b D I)
    (fibreData a.Q b s h i A) I (pw a.p a.J * D * H) X A (succ h) (by
      intro k hk
      have u := prepend hb (prepend hs (prepend hi (prepend hk (prepend hm
        (by simp [Uses] : Uses (theory M v) [])))))
      rcases active h hh k hk with hh' | hz
      · have z := prepend hh' u
        exact close (maximal M v) z (ordinal_bound a b D I s t h i A k (ctx z 1)
          (ctx z 2) (ctx z 3) (ctx z 4) (ctx z 5) (.inl (ctx z 0)))
      · have z := prepend hz u
        exact close (maximal M v) z (ordinal_bound a b D I s t h i A k (ctx z 1)
          (ctx z 2) (ctx z 3) (ctx z 4) (ctx z 5) (.inr (ctx z 0))))
  have z := prepend d (by simp [Uses] : Uses (theory M v) [])
  refine close (maximal M v) z (le_congr ?_ (charge_congr _ _ (pattern_at _ _ _ _ _ _)).eqSymm (ctx z 0))
  refine (swap_last _ _ _ _).eqTrans (congrAdd (congrMul (.eqRefl _) ?_) (congrMul (.eqRefl _) ?_))
  · exact (source_height_body_at a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts
      a.forward a.inverse a.edges a.r s t C i zero h).eqSymm
  · exact (source_charge_body_at C (entry a.marks s) (entry a.marks t) i h).eqSymm

#print axioms swap_last
#print axioms height_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
