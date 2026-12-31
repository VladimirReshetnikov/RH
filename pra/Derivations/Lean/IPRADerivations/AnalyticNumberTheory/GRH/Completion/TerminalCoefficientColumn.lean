import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCoefficientBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConstantTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMetric

/-! # The group column of a restricted packet

Encode the scaled coefficient at each group element by a single
rational constant across all embeddings. The bound on this column
is independent of the response matrices and the support weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total subst_args subst_total)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalProjectedEnergy.Regular (centralKernel subst_centralKernel kernel_coefficient_bound
  scaledCoefficient subst_scaledCoefficient)
open RationalSymmetricFactorization (symmetric subst_symmetric)
open TerminalGeneratorProjection (target subst_target constantTarget subst_constantTarget
  constant_target_at)
open TerminalRestrictedMetric (coefficients)
open TerminalThetaPolynomial (group)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f N m i t w : PTm n} {c : PTm 2}

def body (c : PTm 2) : PTm 3 :=
  let a := var 2
  constantTarget (fstT a) (scaledCoefficient c (fstT (sndT a)) (var 0) (sndT (sndT a)))

def column (c : PTm 2) (m N w : PTm n) :=
  table (body c) N one (pairT m (pairT N w))

def packet (c : PTm 2) (R S m N w : PTm n) :=
  pairT R (pairT S (column c m N w))

ipra_subst column [subst_table]
ipra_subst packet [subst_column]

theorem column_at (c : PTm 2) (m w : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (column c m N w) t zero ≐ constantTarget m (scaledCoefficient c N t w) := by
  ipra_table ht (le_refl one) [body,subst_constantTarget,subst_scaledCoefficient]

theorem group_at (c : PTm 2) (R S m w : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (group (packet c R S m N w)) t zero ≐
      constantTarget m (scaledCoefficient c N t w) := by
  have e : Γ ⊢[PRAAx] group (packet c R S m N w) ≐ column c m N w :=
    (snd_pair R (pairT S (column c m N w))).sndE
  exact (RationalMatrixAlgebra.cell_congr e (.eqRefl _) (.eqRefl _)).eqTrans (column_at c m w ht)

theorem target_at (c : PTm 2) (R S w : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] target (cell (group (packet c R S m N w)) t zero) m i ≐
      embed (scaledCoefficient c N t w) := by
  ipra_rw [group_at c R S m w ht] using [subst_target]
  exact constant_target_at _ _ _ hi

theorem packet_coefficients (R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pr : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (sym : Γ ⊢[PRAAx] symmetric (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let N := total q p d f
    Γ ⊢[PRAAx] coefficients (packet c R S m N w) m i N := by
  intro N
  unfold coefficients
  ipra_enter [ht] with [hq,hp,pr,sym,hi] using [N,subst_total,subst_args,subst_centralKernel,
    subst_idempotent,subst_symmetric,subst_packet]
  exact bound_congr (target_at c (Syn.shift R) (Syn.shift S) (Syn.shift w) ht hi).eqSymm
    (.eqRefl _) (.eqRefl one) (kernel_coefficient_bound hq hp pr sym ht)

#print axioms column_at
#print axioms group_at
#print axioms target_at
#print axioms packet_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
