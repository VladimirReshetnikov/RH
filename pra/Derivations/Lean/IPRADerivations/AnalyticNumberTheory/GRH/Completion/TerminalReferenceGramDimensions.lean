import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKernelTransport

/-! # A full reference sample has a coordinate and a group element

With no group terms all packet sums vanish. With no coordinates every
class map has empty input. In either case every vector is null after
applying the filling, even when the filling is not injective. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianKernelTransport (first_nonnull null_of_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianRationalMonicReduction (singleton)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRowElimination (nullRows null_at)
open GaussianRationalSyntheticDivision (qone)
open RationalArithmetic (select_one select_zero)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalGeneratorReference (referenceClasses subst_referenceClasses at_reference)
open TerminalGeneratorSide (reference subst_reference)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c b N k G p : PTm n}

private theorem empty_cell (U m i y G X r j : PTm n) (e : Γ ⊢[PRAAx] G ≐ zero) :
    Γ ⊢[PRAAx] TerminalGeneratorReference.reference U m i y G X r j ≐ qzero := by
  ipra_rw [e] using [TerminalGeneratorReference.subst_reference]
  unfold TerminalGeneratorReference.reference
  ipra_cases (lt_or_le j r) as [early,late]
  · exact (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ early))).eqTrans
      (GaussianRationalFiniteSum.sum_zero _ _)
  · exact (select_zero _ _ _ ((Common.congrSg late).eqTrans Signum.sg_zero)).eqTrans
      (GaussianRationalFiniteSum.sum_zero _ _)

private theorem empty_class (P m i X r v : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (h : Γ ⊢[PRAAx] (N ≐ zero) ⋎ (G ≐ zero)) :
    Γ ⊢[PRAAx] nullRows (entry (referenceClasses P m i c N k G X r) p) N k v := by
  refine null_of_zero _ _ _ _ ?_
  ipra_enter [hy,hj] with [hp,h] using [subst_cell,subst_entry,subst_referenceClasses]
  ipra_cases h as [e,e] with [hp,hy,hj]
  · exact .botE _ (le_lt_absurd _ (zero_le _) (lt_congr (.eqRefl _) e hy))
  · exact (at_reference _ _ _ _ _ _ _ _ _ _ _ _ hp hy hj).eqTrans (empty_cell _ _ _ _ _ _ _ _ e)

theorem empty_null (F P m i X r v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] (N ≐ zero) ⋎ (G ≐ zero)) :
    Γ ⊢[PRAAx] nullRows (reference F P m i c b N k G X r) (b*c) k v := by
  unfold nullRows
  ipra_enter [ht] with [hb,h] using [subst_reference]
  ipra_scope t sh Δ shifting [F,P,m,i,c,b,N,k,G,X,r,v]
  have pos := Common.pos_of_one_le hb
  have hp := Division.quo_lt_of_lt_mul pos ht
  have qr := div_mod_at (x := t) pos
  have hz := empty_class (k := k') P' m' i' X' r' v' hp h
  have mul := left_map_preserves_null (matrix F' b' N') _ b' N' k' v' hz
  ipra_rw [qr.andE₁]
  exact (block_dot F' (referenceClasses P' m' i' c' N' k' G' X' r') _ _ _ _ _ _ _ hb hp qr.andE₂).eqTrans
    (null_at _ _ _ _ _ mul qr.andE₂)

theorem positive_dimensions (F P m i X r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rank (reference F P m i c b N k G X r) (b*c) k ≐ k) :
    Γ ⊢[PRAAx] le one N ⋏ le one G := by
  have z := first_nonnull (reference_shape _ _ _ _ _ _ _ _ _ _ _) h hk
  have nz : Γ ⊢[PRAAx] neg ((N ≐ zero) ⋎ (G ≐ zero)) :=
    .impI (z.wk.impE (empty_null F P m i X r (singleton qone) hb.wk Prf.hyp0))
  refine .andI (.orE (zero_or_succ N) ?_ ?_) (.orE (zero_or_succ G) ?_ ?_)
  · exact .botE _ (nz.wk.impE (.orI₁ Prf.hyp0))
  · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _)
  · exact .botE _ (nz.wk.impE (.orI₂ Prf.hyp0))
  · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _)

#print axioms empty_null
#print axioms positive_dimensions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
