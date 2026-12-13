import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountTests

/-! A single nonzero coefficient forces a surviving coordinate after multiplication by the direction determinants. In a generated model that coordinate is named by a term, even for a nonstandard degree and precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem zero_iff (g : Generated M x) (X D : PTm 1) :
    zeroCoordinates X D ∈ theory M x ↔
      ∀ l : PTm 1, lt l D ∈ theory M x → (entry X l ≐ zero) ∈ theory M x := by
  rw [zeroCoordinates,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_entry,PTm.subst_zero,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  rfl

theorem surviving_coordinate (g : Generated M x) (p D S H m J U M₀ K A B E N r Q Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hD : le one D ∈ theory M x) (hi : lt i D ∈ theory M x)
    (live : (rem (entry Y i) (pw p (succ H)) ≐ zero) ∉ theory M x) :
    let Z := networkProduct p D S H m J U M₀ K A B E N r Q
    ∃ l : PTm 1, lt l (width (liftPacket p D S H)) ∈ theory M x ∧
      (entry (liftMul p D S H Z Y) l ≐ zero) ∉ theory M x := by
  intro Z
  by_contra! none
  have zeroes := (zero_iff g (liftMul p D S H Z Y) _).mpr none
  have use := prepend hp (prepend hD (prepend zeroes (prepend hi
    (by simp [Uses] : Uses (theory M x) []))))
  apply live
  apply close (maximal M x) use
  have h := cancel_network p D S H m J U M₀ K A B E N r Q (item use 0) (item use 1) Y (item use 2)
  ipra_elim h at i with [Prf.hyp3] using [multiple,subst_entry]

#print axioms zero_iff
#print axioms surviving_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
