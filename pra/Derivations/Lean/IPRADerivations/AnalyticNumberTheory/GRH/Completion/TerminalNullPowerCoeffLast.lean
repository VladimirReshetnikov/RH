import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAssemble
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerMonoDecrease
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerMonoNormalized
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerIdentityRead

/-! Evaluate a positive last-letter block by the coefficient formula at the preceding degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalizedRow (q F M i X a N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ cell (Syn.shift X) (var 0) (Syn.shift a) ≐
    scalarVector (Syn.shift q) (Syn.shift F) one (cell (Syn.shift M) (Syn.shift i) (var 0)))
ipra_subst normalizedRow [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_scalarVector]

theorem normalized_at (q F M i X a N v : PTm n)
    (h : Γ ⊢[PRAAx] normalizedRow q F M i X a N) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] cell X v a ≐ scalarVector q F one (cell M i v) := by
  ipra_elim h at v with [hv] using [normalizedRow,subst_cell,subst_scalarVector]

theorem lower_degree (b j N k v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hv : Γ ⊢[PRAAx] lt v N)
    (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts b j N) N ≐ succ k) :
    Γ ⊢[PRAAx] totalDegree (degreeCounts b (monus j (pw b v)) N) N ≐ k := by
  have h := degree_decrease _ _ _ _ hv (lower_decrease _ _ _ _ hb hj hv pos)
  exact add_right_cancel (h.eqTrans (deg.eqTrans (show Γ ⊢[PRAAx] succ k ≐ k+one by ipra_ring)))

theorem last_letter (p F S H M d N i X a k j v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (ih : Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) (hv : Γ ⊢[PRAAx] lt v N)
    (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts (succ d) j N) v))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j N) N ≐ succ k) :
    let b := succ d
    let q := pw p (succ H)
    let P := power p F S H (linear M d N i) k
    Γ ⊢[PRAAx] liftMul p F S H (cell M i v) (coeff q F P (monus j (pw b v))) ≐
      scalarVector q F (mode b j N v) (liftMonomial p F S H X a (degreeCounts b j N) N) := by
  intro b q P
  have hb := Common.one_le_succ (Γ := Γ) d
  have smaller := lower_degree b j N k v hb hj hv pos deg
  have law := (coefficient_law_at _ _ _ _ _ _ _ _ _ _ _ _ ih
    (lt_of_le_of_lt (Common.monus_le_self j (pw b v)) hj)).impE smaller
  have mul := normalized_mul p F S H _ _ (liftMonomial p F S H X a (degreeCounts b (monus j (pw b v)) N) N)
    (multinomial (degreeCounts b (monus j (pw b v)) N) N)
    hp hF (normalized_at _ _ _ _ _ _ _ _ row hv)
  refine (product_congr _ _ _ (.eqRefl _) law).eqTrans ?_
  refine mul.eqTrans ?_
  ipra_rw [lift_monomial_decrease p F S H X a _ _ N v hp hF hv
    (lower_decrease b j N v hb hj hv pos),mode_of_positive b j N v pos] using [subst_scalarVector]

#print axioms normalized_at
#print axioms lower_degree
#print axioms last_letter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
