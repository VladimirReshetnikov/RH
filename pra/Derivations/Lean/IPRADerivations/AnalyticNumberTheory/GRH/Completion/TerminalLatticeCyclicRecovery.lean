import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicSign

/-! Use the last original sample as well as the Hankel entries.
Any exact model with a monic power relation and a nonsingular
trace table determines the solver coefficients uniquely. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending transition_entry)
open TerminalTraceRecovery (trace matrix subst_matrix vector subst_vector at_vector moments
  subst_moments modulus subst_modulus at_modulus nonsingular subst_nonsingular)
open RationalGaussianEmbedding (embed embed_negative embed_congr embed_one embed_multiply embed_canonical)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (qnegative)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalMatrixFiniteSums (negative_body_at sum_negative scalarBody scalar_body_at subst_scalarData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement)
open GaussianRationalMonicReduction (singleton_lookup)
open TerminalLatticePolynomial (power subst_power exactTraces subst_exactTraces)
open TerminalTraceRecovery (subst_trace)
open RationalGaussianEmbedding (subst_embed)
open SpreadMatrixTrace (tr subst_tr)
open TerminalIndexedColumn (first equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initial (A s T m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m + Syn.shift m) ⟶
    embed (trace (Syn.shift T) (var 0)) ≐ tr (power (Syn.shift A) (Syn.shift s) (var 0)) (Syn.shift s))

ipra_subst initial [Syn.shift_subst,Syn.subst_shift]

theorem initial_at (A s T m i : PTm n)
    (t : Γ ⊢[PRAAx] initial A s T m) (hi : Γ ⊢[PRAAx] lt i (m+m)) :
    Γ ⊢[PRAAx] embed (trace T i) ≐ tr (power A s i) s := by
  ipra_specialize t at i as u with [hi] using [initial,subst_trace,subst_embed,subst_tr,subst_power]
  exact u

theorem initial_prefix (A s T m : PTm n) (t : Γ ⊢[PRAAx] initial A s T m) :
    Γ ⊢[PRAAx] exactTraces A s T m := by
  unfold exactTraces
  ipra_enter [hi] with [t] using [subst_initial,subst_trace,subst_embed,subst_tr,subst_power]
  exact initial_at _ _ _ _ _ t (le_trans (le_succ_self _) hi)

theorem solves (A P s T m : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] relation A P s m) (t : Γ ⊢[PRAAx] initial A s T m) :
    Γ ⊢[PRAAx] first (moments T (modulus T m) m) (moments T (ascending P m) m) m := by
  unfold first equal
  ipra_enter [hi] with [hs,hn,h,t] using [subst_nonsingular,subst_relation,subst_initial,
    subst_moments,subst_modulus,subst_ascending]
  ipra_scope i sh Δ shifting [m]
  have u : Δ ⊢[PRAAx] lt (i+m') (m'+m') :=
    le_congr (succ_add i m') (.eqRefl _) (Common.add_le_add hi (le_refl m'))
  have e := (initial_at _ _ _ _ _ t u).eqTrans (tail_at _ _ _ _ _ _ hs hi h (initial_prefix _ _ _ _ t)).eqSymm
  exact (at_modulus _ _ _ hn hi).eqTrans ((embed_negative _).eqTrans
    ((negative_congr e).eqTrans (signed_moment _ _ _ _ hi).eqSymm))

theorem recover (A P s T m i : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] relation A P s m) (t : Γ ⊢[PRAAx] initial A s T m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (entry (modulus T m) i) ≐ qnegative (embed (entry P (slot m i))) :=
  (TerminalTraceDual.unique _ _ _ _ _ hn (solves _ _ _ _ _ hs hn h t) hi).eqTrans (opposite _ _ _ hi)

#print axioms initial_at
#print axioms initial_prefix
#print axioms solves
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
