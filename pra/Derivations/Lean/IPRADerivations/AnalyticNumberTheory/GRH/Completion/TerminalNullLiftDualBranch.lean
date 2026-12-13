import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualExchange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordLower

/-! Place the predecessor multiplicity inside each summand of the lifted product. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  scalarVector subst_scalarVector scalar_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries product_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LiftSubst (count subst_count exponent subst_exponent vector subst_vector initial subst_initial
  product subst_product expansion subst_expansion expanded subst_expanded coeff subst_coeff)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open VectorGrid (read_row read_column)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def branch (p F S H M d N U a b i j l : PTm n) :=
  active d N a i * active d U b j *
    entry (liftMul p F S H (cell M i j) (scaled p F S H M d N U (lower d a i) (lower d b j))) l
ipra_subst branch [subst_active,subst_entry,subst_liftMul,subst_cell,subst_scaled,subst_lower]

def datum (p F S H M d N U a b l : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H))
    (pairT (pairT M l) (pairT (pairT d (pairT N U)) (pairT a b)))
ipra_subst datum

def branches : PTm 3 :=
  let u := fstT (var 2)
  let s := fstT (sndT (var 2))
  let t := sndT (sndT (var 2))
  let m := sndT (fstT t)
  branch (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT s) (fstT (fstT t)) (fstT m) (sndT m) (fstT (sndT t)) (sndT (sndT t))
    (var 0) (var 1) (sndT s)

theorem branch_at (p F S H M d N U a b i j l : PTm n) :
    Γ ⊢[PRAAx] inst3 branches i j (datum p F S H M d N U a b l) ≐
      branch p F S H M d N U a b i j l := by
  ipra_eval [branches,datum,subst_branch]

theorem branch_scale (p F S H M d N U a b i j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let A := component p F S H M d N U (lower d a i) (lower d b j)
    Γ ⊢[PRAAx] rem (branch p F S H M d N U a b i j l) q ≐
      rem (previous d N a i * (active d U b j * entry (liftMul p F S H (cell M i j) A) l)) q := by
  intro q A
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  have e := lift_scale_right_at p F S H (cell M i j) A _ (multiplicity d N (lower d a i)) l hp hF hl
    (HeckeColengthResidueSums.scalar_vector_coordinates _ _ _ _)
  refine (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos e)).eqTrans ?_
  unfold previous
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

theorem branch_term (p F S H M d N U a b i j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let P := expanded p F S H M d U N (lower d a i)
    let x := termData p F S H P M d U i b
    Γ ⊢[PRAAx] rem (inst2 (rowB branches) j (pairT i (datum p F S H M d N U a b l))) q ≐
      rem (previous d N a i * inst2 (coordinateBody termWeight termVector) j (pairT x l)) q := by
  intro q P x
  refine (congrAp2 remF ((read_row _ _ _ _).eqTrans
    (branch_at _ _ _ _ _ _ _ _ _ _ _ _ _)) (.eqRefl q)).eqTrans ?_
  refine (branch_scale _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl).eqTrans ?_
  refine congrAp2 remF (congrMul (.eqRefl _) (Prf.eqSymm ?_)) (.eqRefl _)
  exact (coordinate_body_at _ _ _ _ _).eqTrans (congrMul
    (term_weight_at _ _ _ _ _ _ _ _ _ _ _)
    (entry_congr (term_vector_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms branch_at
#print axioms branch_scale
#print axioms branch_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
