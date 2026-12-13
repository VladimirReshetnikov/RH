import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentReflect

/-! Use the common determinant twist to keep an actual moment live
at precision p^(H+1). The rank bounds suffice for the twist factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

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
open MinorLift (transform)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open HeckeColengthResidueUnitSearch (coordinateVector)
open SpreadCodedPAdicIntegrality (sDivisible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem shifted_live (g : Generated M x) (H k i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (hm : ∀ s : PTm 1, lt s a.Q ∈ theory M x → le (a.family s).rank a.m ∈ theory M x)
    (hi : lt i a.degree ∈ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry (liftMul a.p a.degree a.S H (a.commonFactor H k)
        (coordinateVector a.degree i)) l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have base := prepend hp (prepend hi nil)
  have pos := close (maximal M x) base (a.positive (item base 0))
  have live := close (maximal M x) base (unit_survives a.p a.degree H i (item base 0) (item base 1))
  refine twist_product_witness g a.p a.degree a.S H (a.squares H) (a.exponents k) a.Q
    (coordinateVector a.degree i) i hp pos ?_ hi live
  intro s hs
  have ctx := prepend hp (prepend hk (prepend hs (prepend (hm s hs) nil)))
  exact close (maximal M x) ctx (a.twist_site H k s (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

theorem survives (g : Generated M x) (H k b e : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (hm : ∀ s : PTm 1, lt s a.Q ∈ theory M x → le (a.family s).rank a.m ∈ theory M x)
    (h : labelRange (degreeCounts b e a.Q) a.Q (pw a.p a.spacing) ∈ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ sDivisible a.p (succ H)
      (fstT (moment (transform a H k l) a.degree a.Q (succ (MinorLift.horizon a)) b e)) ∉ theory M x := by
  have base := prepend hp (prepend h (by simp [Uses] : Uses (theory M x) []))
  have hi := close (maximal M x) base (band_limit a.p a.J a.spacing (degreeCounts b e a.Q) a.Q
    (le_trans Common.one_le_two (item base 0).andE₁) (item base 1))
  obtain ⟨l,hl,live⟩ := shifted_live a g H k _ hp hk hm hi
  refine ⟨l,hl,?_⟩
  intro bad
  have ctx := prepend bad base
  exact live (close (maximal M x) ctx (reflect _ _ _ _
    (network_value a H k l b e (item ctx 1) (item ctx 2)) (item ctx 0)))

#print axioms shifted_live
#print axioms survives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
