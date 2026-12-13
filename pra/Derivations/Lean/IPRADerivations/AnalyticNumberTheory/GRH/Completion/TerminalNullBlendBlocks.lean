import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendNonzero

/-! Reduce nonvanishing at a site to the determinant and the selected label weights in each block. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_of_representation value_multiply)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_multiply canonical_axis_roundtrip)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open TerminalInverseRank (prime_two)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianScalarDeterminant (scalarDet)
open GaussianPolynomialDeterminantTerms (cell)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem product_in_model (g : Generated M x) (A : PTm 2) (N y : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → realNonzero (inst2 A i y) ∈ theory M x) :
    realNonzero (qprod A N y) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶
      realNonzero (inst2 A (var 0) (Syn.shift y))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_realNonzero,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend f (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (realNonzero_product A N y (item ctx 0))

def block (G C s V : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  realNonzero (scalarDet (GaussianPolynomialDeterminantTerms.cell G s (sndT V)) (sndT V)) ∈ Ω ∧
  ∀ i : PTm 1, lt i (sndT V) ∈ Ω →
    realNonzero (GaussianPolynomialDeterminantTerms.cell (entry C s) (sndT V) (entry (fstT V) i)) ∈ Ω

theorem block_product (g : Generated M x) (G C s V : PTm 1)
    (h : block G C s V (theory M x)) :
    realNonzero (MinorSubst.factorAt G C s V) ∈ theory M x := by
  have w : realNonzero (MinorSubst.weightProduct (entry C s) V) ∈ theory M x := by
    refine product_in_model g _ _ _ ?_
    intro i hi
    have ctx := prepend (h.2 i hi) (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (realNonzero_congr (MinorSubst.weight_at _ _ _) (item ctx 0))
  have ctx := prepend h.1 (prepend w (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (realNonzero_mul (product_canonical _ _ _) (item ctx 0) (item ctx 1))

theorem site_product (g : Generated M x) (G C S V r : PTm 1)
    (h : ∀ j : PTm 1, lt j r ∈ theory M x →
      block G C (entry S j) (entry V j) (theory M x)) :
    realNonzero (MinorSubst.factorProduct G C S V r) ∈ theory M x := by
  refine product_in_model g _ _ _ ?_
  intro j hj
  have ctx := prepend (block_product g _ _ _ _ (h j hj)) (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (realNonzero_congr
    (MinorSubst.factor_body_at zero zero G C zero S V j) (item ctx 0))

#print axioms product_in_model
#print axioms block_product
#print axioms site_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
