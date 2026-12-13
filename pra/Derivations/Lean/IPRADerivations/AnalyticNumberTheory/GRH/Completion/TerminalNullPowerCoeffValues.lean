import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffLast

/-! Apply the two cases for the last letter at a specified coordinate of the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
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

theorem block_value (p F S H M d N i X a k j l v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (ih : Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k)
    (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j N) N ≐ succ k)
    (hl : Γ ⊢[PRAAx] lt l F) (hv : Γ ⊢[PRAAx] lt v N) :
    let b := succ d
    let q := pw p (succ H)
    let Q := linear M d N i
    let A := degreeCounts b j N
    Γ ⊢[PRAAx] rem (chunk p F S H (power p F S H Q k) Q v j l) q ≐
      rem (mode b j N v * entry (liftMonomial p F S H X a A N) l) q := by
  intro b q Q A
  ipra_cases (zero_or_succ (entry A v)) as [hz,nonzero] with [hp,hF,row,ih,hk,hj,deg,hl,hv]
  · exact congrAp2 remF ((block_absent p F S H M d N i k v j l hk hv hz).eqTrans
      (mul_eq_zero_of_left (mode_zero b j N v hz)).eqSymm) (.eqRefl _)
  have pos := Common.one_le_of_pos nonzero
  have fit := place_le_index b j N v (Common.one_le_succ _) hj hv pos
  have last := last_letter p F S H M d N i X a k j v hp hF row ih hj hv pos deg
  exact (block_linear p F S H _ M d N i v j l hp hF hv fit hl).eqTrans
    ((entry_congr last (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ hl))

theorem block_values (p F S H M d N i X a k j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (ih : Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k)
    (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j N) N ≐ succ k)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let Q := linear M d N i
    Γ ⊢[PRAAx] blockValues p F S H (power p F S H Q k) Q (succ d) j N l (pw p (succ H))
      (entry (liftMonomial p F S H X a (degreeCounts (succ d) j N) N) l) := by
  dsimp only [blockValues]
  ipra_enter [hv] with [hp,hF,row,ih,hk,hj,deg,hl] using [subst_prime,subst_normalizedRow,
    subst_allCoefficients,totalDegree,subst_degreeCounts,subst_power,subst_linear,subst_liftMonomial,subst_entry]
  exact block_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF row ih hk hj deg hl hv

#print axioms block_value
#print axioms block_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
