import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanDenominators
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumIntegralCoordinateRows
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant

/-! The integer trace tests apply directly to the rational cells of
the native quadratic/cyclotomic coordinate table. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCoordinateReadback

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicProgramTable (cyclotomicDegree)
open CyclotomicRowsIntegerScalars (denominator_congr)
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalGaussianEmbedding (embed embed_multiply)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalSupMetric (denominatorOf)
open TerminalVacuumGaussianIntegral (integer integer_congr)
open TerminalVacuumIntegralCoordinateRows (scaled table table_integral_read)
open TerminalVacuumQuadraticTraceScale (trace betaTrace)
open TerminalVacuumRamanujanDenominators (integralMoments scaled_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same conductor scale clears a scalar rational coefficient
when the original phase row uses its real embedding. -/
theorem scaled_real (f : PTm 2) (k N x i a : PTm n) (hP : Γ ⊢[PRAAx] le two (succ k))
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k)) (hi : Γ ⊢[PRAAx] lt i (succ N))
    (read : Γ ⊢[PRAAx] inst2 f i x ≐ embed a) (h : Γ ⊢[PRAAx] integralMoments f (succ k) (succ N) x) :
    Γ ⊢[PRAAx] denominatorOf (scaled (succ k) a) ≐ one := by
  have e := (embed_multiply (Γ := Γ) _ a).eqTrans (qmul_congr (embed_natural (succ k)) read.eqSymm)
  have integral : Γ ⊢[PRAAx] integer (embed (scaled (succ k) a)) :=
    integer_congr e (scaled_integral f k N x i hP width hi h)
  have canonical := RationalArithmetic.multiply_guard (Γ := Γ) (GaussianRationalSyntheticBounds.natCode (succ k)) a
  have first : Γ ⊢[PRAAx] fstT (embed (scaled (succ k) a)) ≐ scaled (succ k) a :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ canonical)
  exact (denominator_congr first).eqSymm.eqTrans integral.andE₁

/-- The two Ramanujan moment tests supply the cyclotomic part of the
existing native table readback at the original rational cells. -/
theorem table_read (f g : PTm 2) (d k N x y G m i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hP : Γ ⊢[PRAAx] le two (succ k)) (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k))
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (cop : Γ ⊢[PRAAx] gcd d (succ k) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i m) (hiN : Γ ⊢[PRAAx] lt i (succ N)) :
    let a := entry (entry G i) one
    let b := entry (entry G i) zero
    (Γ ⊢[PRAAx] wellFormed a) → (Γ ⊢[PRAAx] wellFormed b) →
    (Γ ⊢[PRAAx] denominatorOf (trace a b) ≐ one) →
    (Γ ⊢[PRAAx] denominatorOf (betaTrace (half d) a b) ≐ one) →
    (Γ ⊢[PRAAx] inst2 f i x ≐ embed a) → (Γ ⊢[PRAAx] inst2 g i y ≐ embed b) →
    (Γ ⊢[PRAAx] integralMoments f (succ k) (succ N) x) →
    (Γ ⊢[PRAAx] integralMoments g (succ k) (succ N) y) →
    (Γ ⊢[PRAAx] (RationalIntegerNormalization.normalize (TerminalVacuumFourierShiftRows.read (table G m) i one) one ≐ a) ⋏
      (RationalIntegerNormalization.normalize (TerminalVacuumFourierShiftRows.read (table G m) i zero) one ≐ b)) := by
  intro a b ha hb tu tv ra rb ia ib
  have ca := scaled_real f k N x i a hP width hiN ra ia
  have cb := scaled_real g k N y i b hP width hiN rb ib
  have scale (u : PTm n) : Γ ⊢[PRAAx] denominatorOf (scaled (pw (succ k) one) u) ≐ denominatorOf (scaled (succ k) u) := by
    ipra_congr (denominatorOf (scaled (var 0) (var 1)) : PTm 2) with [Common.pw_one (succ k),.eqRefl u]
      using [scaled,RationalArithmetic.subst_multiply,RationalIntegerNormalization.subst_normalize,RationalSupMetric.subst_denominatorOf,one]
  exact table_integral_read d (succ k) one G m i hd (Common.one_le_succ k) class7 cop hi
    ha hb tu tv ((scale a).eqTrans ca) ((scale b).eqTrans cb)

#print axioms scaled_real
#print axioms table_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCoordinateReadback
