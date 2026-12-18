import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledDiagram

/-! # A volume diagram starting at a normalized class metric

For a level of index z and a coefficient space of dimension b, divide the
class sum by z b. The reciprocal weight of a class with stabilizer of
order w is then 1/(z b w). The same calculation allows a level independent
of the operators and also allows separate metrics for the single lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalClassMetric

open_ipra
open RationalFullRankSolver (fullColumns)
open RationalGramDiagonal (positiveWeights)
open RationalLiftChainExchange (triangleRegular detBody)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalMatrixAlgebra (identityMat)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)
open RationalPulledMetric (commuting diagram common common_regular)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {w S A B : PTm 2} {C : PTm 3}
  {z b c d G V q : PTm 1} {m x : PTm n}

def orders (w : PTm 2) (z b : PTm 1) :=
  readAt z (var 1 : PTm 2) * readAt b (var 1) * w

def initial (w : PTm 2) (z b c d G V : PTm 1) :=
  metric (orders w z b) G V c b d (var 0)

theorem orders_at (w : PTm 2) (z b : PTm 1) (i x : PTm n) :
    inst2 (orders w z b) i x = readAt z x * readAt b x * inst2 w i x := by
  simp only [orders,inst2,PTm.subst_mul,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem initial_at (w : PTm 2) (z b c d G V : PTm 1) (x : PTm n) :
    readAt (initial w z b c d G V) x = metric (orders w z b)
      (readAt G x) (readAt V x) (readAt c x) (readAt b x) (readAt d x) x := by
  simp only [initial,readAt,subst_metric,Syn.subst_var,Matrix.cons_val_zero]

theorem orders_positive (hz : Γ ⊢[PRAAx] le one (readAt z x))
    (hb : Γ ⊢[PRAAx] le one (readAt b x))
    (hw : Γ ⊢[PRAAx] positiveWeights w (readAt c x) x) :
    Γ ⊢[PRAAx] positiveWeights (orders w z b) (readAt c x) x := by
  unfold positiveWeights
  ipra_enter [hi] with [hz,hb] using [subst_readAt]
  rw [orders_at]
  have h := hw.allOpen
  simp only [Syn.shift,subst_readAt] at h
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hb) (h.wk.impE hi)

theorem initial_regular (hz : Γ ⊢[PRAAx] le one (readAt z x))
    (hb : Γ ⊢[PRAAx] le one (readAt b x))
    (hw : Γ ⊢[PRAAx] positiveWeights w (readAt c x) x)
    (sym : Γ ⊢[PRAAx] symmetric (readAt G x) (readAt b x))
    (pos : Γ ⊢[PRAAx] positivePivots (readAt G x) (readAt b x))
    (rank : Γ ⊢[PRAAx] fullColumns (readAt V x) (readAt c x * readAt b x) (readAt d x)) :
    Γ ⊢[PRAAx] nonzero (determinant (readAt (initial w z b c d G V) x) (readAt d x)) := by
  rw [initial_at]
  exact nonsingular (orders_positive hz hb hw) sym pos rank

theorem tests (hz : Γ ⊢[PRAAx] le one (readAt z x))
    (hb : Γ ⊢[PRAAx] le one (readAt b x))
    (hw : Γ ⊢[PRAAx] positiveWeights w (readAt c x) x)
    (sym : Γ ⊢[PRAAx] symmetric (readAt G x) (readAt b x))
    (pos : Γ ⊢[PRAAx] positivePivots (readAt G x) (readAt b x))
    (rank : Γ ⊢[PRAAx] fullColumns (readAt V x) (readAt c x * readAt b x) (readAt d x))
    (s : Γ ⊢[PRAAx] commuting S d m x)
    (a : Γ ⊢[PRAAx] regular A m x) (hB : Γ ⊢[PRAAx] regular (detBody B d) m x)
    (hC : Γ ⊢[PRAAx] triangleRegular C m x) (hq : Γ ⊢[PRAAx] nonzero (readAt q x)) :
    Γ ⊢[PRAAx] (diagram S C d (initial w z b c d G V) A B q).tests
      (readAt d x) (identityMat (readAt d x)) (readAt q x) m x :=
  RationalPulledMetric.tests s (initial_regular hz hb hw sym pos rank) a hB hC hq

theorem common_tests (hz : Γ ⊢[PRAAx] le one (readAt z x))
    (hb : Γ ⊢[PRAAx] le one (readAt b x))
    (hw : Γ ⊢[PRAAx] positiveWeights w (readAt c x) x)
    (sym : Γ ⊢[PRAAx] symmetric (readAt G x) (readAt b x))
    (pos : Γ ⊢[PRAAx] positivePivots (readAt G x) (readAt b x))
    (rank : Γ ⊢[PRAAx] fullColumns (readAt V x) (readAt c x * readAt b x) (readAt d x))
    (s : Γ ⊢[PRAAx] commuting S d m x) (a : Γ ⊢[PRAAx] regular A m x)
    (hC : Γ ⊢[PRAAx] triangleRegular C m x) (hq : Γ ⊢[PRAAx] nonzero (readAt q x)) :
    let H := initial w z b c d G V
    Γ ⊢[PRAAx] (diagram S C d H A (common H) q).tests
      (readAt d x) (identityMat (readAt d x)) (readAt q x) m x := by
  have h := initial_regular hz hb hw sym pos rank
  exact RationalPulledMetric.tests s h a (common_regular m h) hC hq

#print axioms orders_at
#print axioms initial_at
#print axioms orders_positive
#print axioms initial_regular
#print axioms tests
#print axioms common_tests

end LeanProofs.IPRA.Analysis.RationalClassMetric
