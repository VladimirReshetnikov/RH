import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAbsent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerFactorTotal

/-! Reconstruct a coefficient from last-letter blocks sharing one monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

def blockValues (p F S H P Q b j N l q c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (chunk (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift P) (Syn.shift Q)
      (var 0) (Syn.shift j) (Syn.shift l)) (Syn.shift q) ≐
    rem (mode (Syn.shift b) (Syn.shift j) (Syn.shift N) (var 0) * Syn.shift c) (Syn.shift q))
ipra_subst blockValues [Syn.subst_shift,Syn.shift_subst,subst_chunk,subst_mode]

theorem assemble_blocks (p F S H P Q b j N l q c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hl : Γ ⊢[PRAAx] lt l F)
    (pos : Γ ⊢[PRAAx] le one (totalDegree (degreeCounts b j N) N))
    (len : Γ ⊢[PRAAx] count Q ≐ N)
    (h : Γ ⊢[PRAAx] blockValues p F S H P Q b j N l q c) :
    Γ ⊢[PRAAx] entry (coeff q F (product p F S H P Q) j) l ≐
      rem (multinomial (degreeCounts b j N) N * c) q := by
  refine (coeff_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [product_count,len,modes_total b j N hb hj pos |>.eqSymm] using [subst_partialSum]
  have aux (t : PTm n) (ht : Γ ⊢[PRAAx] le t N) :
      Γ ⊢[PRAAx] rem (partialSum (product p F S H P Q) l (count P*t) j) q ≐
        rem (modes b j N t*c) q := by
    ipra_induct_upto t using [subst_partialSum,subst_product,subst_count,subst_modes]
    · ipra_rw [mul_zero,partial_zero,modes_zero,zero_mul] using [subst_partialSum]
    · ipra_step [ih,hv] with [hq,ht] using [subst_partialSum,subst_product,subst_count,subst_modes]
      have step := h.allOpen.wk.wk.impE (le_trans hv ht)
      ipra_rw [partial_block,modes_succ,add_mul]
      exact rem_add_congr (Common.pos_of_one_le hq) ih step
  exact aux N (le_refl _)

#print axioms assemble_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
