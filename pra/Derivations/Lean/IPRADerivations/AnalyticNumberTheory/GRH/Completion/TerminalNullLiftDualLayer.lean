import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualError

/-! Encode simultaneous balance for one degree as a quantifier-free equality of natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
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

def boxSum (B : PTm 3) (N U x : PTm n) := ap2 (sumF (oB B)) N (pairT U x)
ipra_subst boxSum [subst_pairT]

def allCells (B : PTm 3) (N U x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift U)) ⟶
    inst3 B (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero))
ipra_subst allCells [Syn.subst_shift,Syn.shift_subst,subst_inst3]

theorem box_at (B : PTm 3) (N U x i j : PTm n)
    (h : Γ ⊢[PRAAx] boxSum B N U x ≐ zero) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] inst3 B i j x ≐ zero := by
  have row := (oB_at B i U x).eqSymm.eqTrans (sum_zero_elim _ h hi)
  exact (read_row _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ row hj)

theorem box_zero (B : PTm 3) (N U x : PTm n)
    (h : Γ ⊢[PRAAx] allCells B N U x) : Γ ⊢[PRAAx] boxSum B N U x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine (oB_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  have row := h.allOpen.wk.impE hi
  have all := row.allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var] at all
  ipra_enter [hj] using [subst_pairT]
  exact (read_row _ _ _ _).eqTrans (all.wk.impE hj)

def checkData (p F S H M L d N U k : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT M L) (pairT (pairT d k) (pairT N U)))
ipra_subst checkData

def checkBody : PTm 3 :=
  let c := fstT (var 2)
  let q := fstT (sndT (var 2))
  let t := sndT (sndT (var 2))
  errorTerm (fstT (fstT c)) (sndT (fstT c)) (fstT (sndT c)) (sndT (sndT c))
    (fstT q) (sndT q) (fstT (fstT t)) (fstT (sndT t)) (sndT (sndT t))
    (var 0) (var 1) (sndT (fstT t))

theorem check_at (p F S H M L d N U a b k : PTm n) :
    Γ ⊢[PRAAx] inst3 checkBody a b (checkData p F S H M L d N U k) ≐
      errorTerm p F S H M L d N U a b k := by
  ipra_eval [checkBody,checkData,subst_errorTerm]

def layer (p F S H M L d N U k : PTm n) :=
  boxSum checkBody (pw (succ d) N) (pw (succ d) U) (checkData p F S H M L d N U k) ≐ zero
ipra_subst layer [subst_boxSum,subst_checkData]

theorem layer_at (p F S H M L d N U a b k : PTm n)
    (h : Γ ⊢[PRAAx] layer p F S H M L d N U k) (room : Γ ⊢[PRAAx] le k d)
    (wa : Γ ⊢[PRAAx] degreeWord d N a k) (wb : Γ ⊢[PRAAx] degreeWord d U b k) :
    Γ ⊢[PRAAx] balanced p F S H M L d N U a b := by
  refine balance_of_error _ _ _ _ _ _ _ _ _ _ _ _ wa wb ((check_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans ?_)
  exact box_at _ _ _ _ _ _ h (MinorSubst.degree_word_bound _ _ _ _ wa room)
    (MinorSubst.degree_word_bound _ _ _ _ wb room)

theorem zero_layer (p F S H M L d N U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] layer p F S H M L d N U zero := by
  refine box_zero _ _ _ _ ?_
  unfold allCells
  ipra_enter [_ha,_hb] with [hp,hF] using [subst_inst3,subst_checkData,subst_prime]
  refine (check_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (error_of_balance _ _ _ _ _ _ _ _ _ _ _ _ ?_)
  exact .impI (.impI (empty_balance _ _ _ _ _ _ _ _ _ _ _ hp.wk.wk hF.wk.wk Prf.hyp0.wk Prf.hyp0))

#print axioms zero_layer
#print axioms box_at
#print axioms box_zero
#print axioms check_at
#print axioms layer_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
