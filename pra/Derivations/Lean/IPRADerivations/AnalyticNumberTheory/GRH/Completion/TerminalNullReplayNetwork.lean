import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayCoupling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySelectors

/-! Read the coupling from the same height tables as the determinant products. The price alternative concerns the actual coefficient of each prime-power cross term. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_coefficient_price (p F S H m J N U M K A B E r Q s a h h' C j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hh : Γ ⊢[PRAAx] le h N) (hh' : Γ ⊢[PRAAx] le h' N)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (degree : Γ ⊢[PRAAx] totalDegree C h ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') :
    let t := entry (entry A a) s
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r t
    let V := replayTable p F S H m J U M K A B E N r
    Γ ⊢[PRAAx] multiple p F (couplingCoefficient p F S H C (entry (V s) h) (entry (V t) h') h j m) ⋎
      le (pw p J) (x.couplingPrice y p F S m J N h h' C j I R) := by
  intro t x y V
  dsimp only [V]
  ipra_rw [replay_table_at p F S H m J U M K A B E N r s h hh,
    replay_table_at p F S H m J U M K A B E N r t h' hh'] using [subst_multiple,subst_couplingCoefficient]
  exact replay_coefficient_price p F S H m J N U M K A B E r Q s a h h' C j I R
    hp hF perm limited hs ha hr degree hj

#print axioms table_coefficient_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
