import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice

/-! The prime-power coefficient estimate applies to the determinant-preserving directions. Only the reductions of the live rows enter the pairing test. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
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

theorem replay_coefficient_price (p F S H m J N U M K A B E r Q s a h h' C j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (degree : Γ ⊢[PRAAx] totalDegree C h ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') :
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r (entry (entry A a) s)
    Γ ⊢[PRAAx] multiple p F (couplingCoefficient p F S H C
      (x.replayedRows p F S H m J N h) (y.replayedRows p F S H m J N h') h j m) ⋎
      le (pw p J) (x.couplingPrice y p F S m J N h h' C j I R) := by
  intro x y
  have he : Γ ⊢[PRAAx] le (entry E a) J := by
    ipra_elim limited at a with [ha] using [boundedEdges,subst_entry]
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,pure]
    with [hp,hF,perm,hs,ha,he,hr,degree,hj]
  · exact .orI₁ (scalar_multiple _ _ _ _ _ hp (.orI₁ div))
  · let i := lastPositive C h
    have hi := pure.andE₁.andE₁
    have test := paired_directions p F S m J N U M K A B E r Q s a h h' i j I R
      hp hF perm hs ha he hr hi hj
    ipra_cases test as [pay,van] with [hp,hF,degree,pure,hi,hj]
    · exact .orI₂ (price_of_pure x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ pure.andE₁ pay)
    · have multiple := pairing_divisible p F S H (entry E a) _ _ _ _ i j m hp hF
        (x.replay_reduce p F S H m J N h hp hF i hi) (y.replay_reduce p F S H m J N h' hp hF j hj) van
      exact .orI₁ (coupling_pure_multiple _ _ _ _ _ _ _ _ _ _ _ _ hp degree pure.andE₁ multiple)

#print axioms replay_coefficient_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
