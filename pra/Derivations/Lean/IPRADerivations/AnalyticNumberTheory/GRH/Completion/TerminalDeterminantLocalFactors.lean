import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountTests

/-! In a generated model each prime can have its own list of factors and valuation estimates. The local determinant only needs a valuation at most that of the single norm used for the global price. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
open TerminalOriginalPrimeExponent (SourceData)
open Primes (prime)
open Fermat (subst_prime)
open Products (fact)
open RationalPrimeValuation (value subst_value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {Γ : List (Fm PTm 1)}

ipra_subst principalBound
ipra_subst principalAt [subst_scalarAt]

variable {M : PRAModel} {x : M.V}

theorem principal_iff (g : Generated M x) (z : SourceData) (R : ZB) (A h r Q N : PTm 1) :
    principalPlaces z R A h r Q N ∈ theory M x ↔
      ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
        principalAt z R A h r p Q (var 0) ∈ theory M x := by
  rw [principalPlaces,all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_prime,subst_principalAt,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  rfl

theorem compare_local (z : SourceData) (u R : ZB) (A h r p Q q m : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (row : Γ ⊢[PRAAx] principalRowAt z u R A h r p q m (var 0))
    (cmp : Γ ⊢[PRAAx] zle (value p (determinant (diagonal q m) m)) (value p Q)) :
    Γ ⊢[PRAAx] principalAt z R A h r p Q (var 0) := by
  have e := principal_at_of_rows z u R A h r p q m (var 0) hp hs row
  unfold principalAt principalBound at e ⊢
  let Z := scalarAt z.baseLogDen (var 0 : PTm 1)
  let F := fact (scalarAt z.far (var 0 : PTm 1))
  ipra_zle zsl e + 𝔞 (Z*Z*(F*scalarAt A (var 0)))*zsl cmp

def localFactors (z : SourceData) (R : ZB) (A h r Q N : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    ∃ (q m : PTm 1) (u : ZB), nonzeroEntries q m ∈ Ω ∧
      principalRowAt z u R A h r p q m (var 0) ∈ Ω ∧
      zle (value p (determinant (diagonal q m) m)) (value p Q) ∈ Ω

theorem principal_of_local (g : Generated M x) (z : SourceData) (R : ZB) (A h r Q N : PTm 1)
    (hrows : localFactors z R A h r Q N (theory M x)) :
    principalPlaces z R A h r Q N ∈ theory M x := by
  apply (principal_iff g z R A h r Q N).mpr
  intro p hi hp
  obtain ⟨q,m,u,hs,row,cmp⟩ := hrows p hi hp
  have use := prepend hp (prepend hs (prepend row (prepend cmp
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) use
    (compare_local z u R A h r p Q q m Prf.hyp0 Prf.hyp1 Prf.hyp2 Prf.hyp3)

#print axioms principal_iff
#print axioms compare_local
#print axioms principal_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
