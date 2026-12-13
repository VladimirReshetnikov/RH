import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstIncrement

/-! Coefficients computed at higher precision can be read at the precision of a row. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (w : PTm 2) (q F P x : PTm n) :=
  weightedVector (lookup w) vectors q F (count P) (pairT P x)
ipra_subst action [subst_weightedVector,subst_count]

def reads (g : PTm 2) (q F P x J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    inst2 g (var 0) (Syn.shift x) ≐ coeff (Syn.shift q) (Syn.shift F) (Syn.shift P) (var 0))
ipra_subst reads [subst_inst2,subst_coeff,Syn.subst_shift,Syn.shift_subst]

theorem row_term (w g : PTm 2) (p k K F P x j l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k K) (hl : Γ ⊢[PRAAx] lt l F)
    (eq : Γ ⊢[PRAAx] inst2 g j x ≐ coeff (pw p K) F P j) :
    Γ ⊢[PRAAx] rem (inst2 (coordinateBody w g) j (pairT x l)) (pw p k) ≐
      rem (inst2 (paired w) j (pairT (pairT P l) (pairT (count P) x))) (pw p k) := by
  have e := (entry_congr eq (.eqRefl l)).eqTrans (coeff_at _ _ _ _ _ hl)
  have pos := Common.pos_of_two_le hp.andE₁
  have low := VectorGrid.lower pos hk (rem_eq_of_eq_rem (Common.pos_pw pos K) e)
  refine (congrAp2 remF (coordinate_body_at _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr (Common.pos_pw pos k) (.eqRefl _) low).eqTrans
    (congrAp2 remF (paired_at _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms row_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
