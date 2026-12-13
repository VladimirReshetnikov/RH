import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentTransport

/-! Every natural coefficient list with a nonvanishing residue at
precision H+1 is detected at that same precision by some real moment
row. This uses the original determinant twist survival argument. -/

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
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem detect_combination (g : Generated M x) (H k X i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (hi : lt i (codeCount a) ∈ theory M x)
    (live : (rem (entry X i) (pw a.p (succ H)) ≐ zero) ∉ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      sDivisible a.p (succ H) (response a H k l X) ∉ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have base := prepend hp (prepend hi nil)
  have hF := close (maximal M x) base (a.positive (item base 0))
  have addr := close (maximal M x) base (Order.mul_lt_mul_left
    (pw_one_le (le_trans Common.one_le_two (item base 0).andE₁) a.J) (item base 1))
  let Y := inserted a H X
  have active : (rem (entry Y (pw a.p a.J * i)) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
    intro bad
    have ctx := prepend bad base
    exact live (close (maximal M x) ctx ((inserted_at a H X i (item ctx 1) (item ctx 2)).eqSymm.eqTrans
      (item ctx 0)))
  have survivesY : ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry (liftMul a.p a.degree a.S H (a.commonFactor H k) Y) l)
        (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
    refine twist_product_witness g a.p a.degree a.S H (a.squares H) (a.exponents k)
      a.Q Y _ hp hF ?_ addr active
    intro s hs
    have ctx := prepend hp (prepend hk (prepend hs (prepend (ok s hs).2.1 nil)))
    exact close (maximal M x) ctx (a.twist_site H k s (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))
  obtain ⟨l,hl,hit⟩ := survivesY
  refine ⟨l,hl,?_⟩
  intro bad
  have ctx := prepend hp (prepend hF (prepend hl (prepend bad (prepend
    (response_value a g H k l X hp) nil))))
  apply hit
  apply close (maximal M x) ctx
  have eq := combine a.p a.degree a.S H (a.commonFactor H k) (pw a.p a.J) X (codeCount a) l
    (item ctx 0) (item ctx 1) (item ctx 2)
  have hd := sDivisible_congr a.p (succ H) (item ctx 4) (item ctx 3)
  exact (twist_reduced a.p a.degree a.S H (a.commonFactor H k) Y l (item ctx 0) (item ctx 2)).eqTrans
    (eq.eqTrans (dvd_congr (numerator_nat _) hd.andE₂))

#print axioms detect_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
