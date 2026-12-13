import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetExpansion

/-! The distinguishing precision is one beyond the order of the scaled target. At that one precision the valuation bound requires an expansion only for a surviving coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetResidueProducts (zeroCoordinates)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Valuation (val)
open TerminalJetDivisibility (fillingJet)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem order_of_expansion (p X w b cost W a : PTm 1)
    (hp : prime p ∈ theory M x) (hx : le one X ∈ theory M x)
    (live : (a ≐ zero) ∉ theory M x)
    (jet : jetExpansion (theory M x) p (val p (pw p w*X)) b cost W a) :
    le (b+monus p one*val p W) (monus p one*(w+val p X+cost)) ∈ theory M x := by
  have cases := close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
    (lt_or_le (monus p one*(w+val p X+cost)) (b+monus p one*val p W))
  exact Or.resolve_left cases (fun low => live (expansion_zero p X w b cost W a hp hx low jet))

theorem one_coordinate_bound (g : Generated M x) (p X w D S m J U M₀ K A B E N r Q Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hx : le one X ∈ theory M x)
    (hD : le one D ∈ theory M x) (hi : lt i D ∈ theory M x)
    (target : let q := pw p (succ (val p (pw p w*X)))
      (rem (entry Y i) q ≐ rem (pw p w*X) q) ∈ theory M x) :
    let H := val p (pw p w*X)
    let Z := networkProduct p D S H m J U M₀ K A B E N r Q
    let V := liftMul p D S H Z Y
    ∃ l : PTm 1, lt l (width (liftPacket p D S H)) ∈ theory M x ∧
      (entry V l ≐ zero) ∉ theory M x ∧
      (∀ b cost W : PTm 1, jetExpansion (theory M x) p H b cost W (entry V l) →
        le (b+monus p one*val p W) (monus p one*(w+val p X+cost)) ∈ theory M x) := by
  intro H Z V
  have live : (rem (entry Y i) (pw p (succ H)) ≐ zero) ∉ theory M x := by
    intro vanish
    have use := prepend hp (prepend hx (prepend target (prepend vanish
      (by simp [Uses] : Uses (theory M x) []))))
    apply (maximal M x).1 use
    have pos := Common.one_le_mul _ _ (pw_one_le
      (le_trans Common.one_le_two (item use 0).andE₁) w) (item use 1)
    exact (Valuation.val_not_dvd (item use 0).andE₁ (Common.pos_of_one_le pos)).impE
      ((item use 2).eqSymm.eqTrans (item use 3))
  obtain ⟨l,hl,nz⟩ := surviving_coordinate g p D S H m J U M₀ K A B E N r Q Y i hp hD hi live
  exact ⟨l,hl,nz,fun b cost W => order_of_expansion p X w b cost W _ hp hx nz⟩

#print axioms order_of_expansion
#print axioms one_coordinate_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
