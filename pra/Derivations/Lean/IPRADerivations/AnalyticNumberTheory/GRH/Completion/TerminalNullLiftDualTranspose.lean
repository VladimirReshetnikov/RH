import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTotal

/-! Derive the lifted coefficient transpose by quantifier-free induction at a fixed radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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

theorem balance_step (p F S H M L d N U a b k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rel : Γ ⊢[PRAAx] adjoint M L N U) (h : Γ ⊢[PRAAx] layer p F S H M L d N U k)
    (room : Γ ⊢[PRAAx] le (succ k) d)
    (wa : Γ ⊢[PRAAx] degreeWord d N a (succ k)) (wb : Γ ⊢[PRAAx] degreeWord d U b (succ k)) :
    Γ ⊢[PRAAx] balanced p F S H M L d N U a b := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hF,rel,h,room,wa,wb] using [subst_prime,subst_adjoint,subst_layer,
    subst_degreeWord,subst_entry,subst_scaled]
  ipra_scope l sh Δ shifting [p,F,S,H,M,L,d,N,U,a,b,k]
  have e := box_reverse p' F' S' H' M' L' d' N' U' a' b' l k' rel wa wb room h
  exact (branch_total _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl wa wb room).eqSymm.eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (branch_total _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl wb wa room))

theorem layer_step (p F S H M L d N U k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rel : Γ ⊢[PRAAx] adjoint M L N U) (h : Γ ⊢[PRAAx] layer p F S H M L d N U k)
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] layer p F S H M L d N U (succ k) := by
  refine box_zero _ _ _ _ ?_
  unfold allCells
  ipra_enter [_ha,_hb] with [hp,hF,rel,h,room] using
    [subst_inst3,subst_checkData,subst_prime,subst_adjoint,subst_layer]
  refine (check_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (error_of_balance _ _ _ _ _ _ _ _ _ _ _ _ ?_)
  exact .impI (.impI (balance_step _ _ _ _ _ _ _ _ _ _ _ _ hp.wk.wk hF.wk.wk rel.wk.wk
    h.wk.wk room.wk.wk Prf.hyp0.wk Prf.hyp0))

theorem layers (p F S H M L d N U k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rel : Γ ⊢[PRAAx] adjoint M L N U) (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] layer p F S H M L d N U k := by
  ipra_induct_upto k using [subst_layer]
  · exact zero_layer _ _ _ _ _ _ _ _ _ hp hF
  · ipra_step [ih,hk] with [hp,hF,rel,room] using [subst_layer,subst_prime,subst_adjoint]
    exact layer_step _ _ _ _ _ _ _ _ _ _ hp hF rel ih (le_trans hk room)

/-- Multinomial-weighted coefficients transpose in the lifted algebra.
The argument uses no division in that algebra, including when the prime divides the factorial. -/
theorem transpose (p F S H M L d N U a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rel : Γ ⊢[PRAAx] adjoint M L N U)
    (wa : Γ ⊢[PRAAx] degreeWord d N a d) (wb : Γ ⊢[PRAAx] degreeWord d U b d) :
    Γ ⊢[PRAAx] balanced p F S H M L d N U a b :=
  layer_at _ _ _ _ _ _ _ _ _ _ _ _ (layers p F S H M L d N U d hp hF rel (le_refl d))
    (le_refl d) wa wb

#print axioms balance_step
#print axioms layer_step
#print axioms layers
#print axioms transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
