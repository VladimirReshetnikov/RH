import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedProbes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointGram

/-! Local integrality of the rectangular array of actual traces.
The pure generator may act on a space of any positive dimension.
The mixed operator can be evaluated directly in this space. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open RationalGaussianEmbedding (embed embed_congr)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalLatticePolynomial (annihilator exactTraces mapped corrected factors subst_factors
  charge_map vector_root)
open TerminalLatticeBlocks (seed repeatMatrix repeat_same repeat_adjusted repeat_annihilator scaled_model)
open TerminalLatticeMixed (action charged exactMoment orbit)
open TerminalCorrectedElement (element shaped)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral)
open TerminalLatticePolynomial (adjusted subst_adjusted subst_annihilator subst_exactTraces)
open TerminalLatticeSpan (commutes subst_commutes)
open TerminalLatticeBlocks (satisfiesMonic subst_satisfiesMonic)
open TerminalLatticeMixed (localTargets localRow subst_charged)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalNormalForm (wellFormed)
open RationalArithmetic (recode_guard recode_equal multiply_guard)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localLine (p A Y s m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ qIntegral (Syn.shift p)
    (mixed (Syn.shift A) (Syn.shift Y) (Syn.shift s) (var 0) (Syn.shift j)))

def localTrace (p A Y s m L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    localLine (Syn.shift p) (Syn.shift A) (Syn.shift Y) (Syn.shift s) (Syn.shift m) (var 0))

ipra_subst localLine [Syn.subst_shift,Syn.shift_subst]
ipra_subst localTrace [Syn.subst_shift,Syn.shift_subst]

theorem monic_traces (p A W s m L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes W (lift A s) s)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A s) (w : Γ ⊢[PRAAx] satisfiesMonic p W s) :
    Γ ⊢[PRAAx] localTrace p (lift A s) (lift W s) s m L := by
  unfold localTrace localLine
  ipra_enter [_hj,_hi] with [hp,k,a,w] using [Fermat.subst_prime,subst_commutes,subst_lift,
    subst_satisfiesMonic,subst_qIntegral,subst_mixed]
  exact of_monic _ _ _ _ _ _ hp k a w

theorem integral_of_trace {p x y : PTm n} (h : Γ ⊢[PRAAx] wellFormed x)
    (e : Γ ⊢[PRAAx] embed x ≐ y) (q : Γ ⊢[PRAAx] qIntegral p y) :
    Γ ⊢[PRAAx] integral p x := by
  have a := qDivisible_congr p zero e.eqSymm q
  have b : Γ ⊢[PRAAx] fstT (embed x) ≐ x := (fst_pair _ _).eqTrans
    (canonical_equal_of_embedding _ _ (recode_guard _) h (RationalGaussianEmbedding.embed_equal _ _ (recode_equal x)))
  exact TerminalLocalCoefficient.transfer _ b.eqSymm a.andE₁.andE₁

theorem targets_of_trace (p T c A F D G V s m u L : PTm n)
    (hs : Γ ⊢[PRAAx] le one s)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (f : Γ ⊢[PRAAx] annihilator F A s m)
    (b : Γ ⊢[PRAAx] localTrace p A (adjusted c A D G V s m u) s m L) :
    Γ ⊢[PRAAx] localTargets p c T F (element F D G V m u) m L := by
  unfold localTargets localRow
  ipra_enter [hj,hi] with [hs,len,hf,t,f,b] using [subst_exactTraces,subst_annihilator,subst_adjusted,
    subst_targets,subst_charged,subst_localTrace,subst_integral,subst_length,subst_rowShape,element,
    RationalMonicSplitProduct.subst_productRemainder,TerminalLocalRemainder.subst_iterate]
  ipra_scope [j,i] sh Δ
  ipra_specialize b at j as r with [hj] using [localTrace,subst_localLine]
  ipra_specialize r at i as q with [hi] using [localLine,subst_qIntegral,subst_mixed]
  exact integral_of_trace (multiply_guard _ _)
    (intrinsic_trace _ _ _ _ _ _ _ _ _ _ _ _ _ hs hi hj len hf t f) q

#print axioms monic_traces
#print axioms integral_of_trace
#print axioms targets_of_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
