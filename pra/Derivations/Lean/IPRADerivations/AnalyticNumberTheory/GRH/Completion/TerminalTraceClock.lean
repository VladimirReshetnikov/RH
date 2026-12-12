import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceSamples
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.FactorTransport.GaussianFactorBudget

/-! A common sampling denominator for all traces needed by the
generator and by every scaled source value. Only the first 2m
exponents are used. The comparison table must retain the same
embedding labels as the sampling table. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFactorBudget (power_monotone_length)
open GaussianGeometricProduct (predecessor_le)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (canonical_unique)
open GaussianRationalMetric (distanceBounded)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_from_representation)
open RationalIntegerNormalization (integerCode_congr normalize normalize_preserves_value)
open TerminalTraceRecovery (signed trace nonsingular matrix moments modulus polynomial)
open TerminalTraceSamples (samples total close exact_trace mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (m R S : PTm n) :=
  succ (num 8*(m*((m+m)*pw R (m+m)*S + pw R (m+m))))

def observed (T i : PTm n) := embed (normalize (signed T i) one)

def comparison (U V T m L R S : PTm n) :=
  close U V m R S (denominator m R S) ⋏
    Fm.all (lt (var 0) (Syn.shift L) ⟶
      distanceBounded (total (Syn.shift V) (Syn.shift m) (var 0))
        (observed (Syn.shift T) (var 0)) one (num 8))

ipra_subst denominator
ipra_subst observed [signed,ZT.subst]
ipra_subst comparison [Syn.subst_shift,Syn.shift_subst]

theorem sufficient (m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i (m+m)) :
    Γ ⊢[PRAAx] le (mesh m R S i) (denominator m R S) := by
  have h := le_of_lt hi
  have h1 := power_monotone_length R (pred i) (m+m) hr (le_trans (predecessor_le i) h)
  have h2 := power_monotone_length R i (m+m) hr h
  have p := le_trans (mul_le_mul_right _ h) (mul_le_mul_left (m+m) h1)
  have w := le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) p
  exact le_trans (mul_le_mul_left (num 8) (mul_le_mul_left m (add_le_add₂
    (mul_le_mul_right S w) h2))) (le_succ_self _)

theorem read (U V T m L R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison U V T m L R S) (hl : Γ ⊢[PRAAx] le L (m+m))
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] ZT.eq (signed (samples U m L) i) (signed T i) := by
  refine exact_trace U V m L R S _ i _ hi (Common.one_le_succ _) h.andE₁
    (sufficient m R S i hr (le_trans hi hl)) ?_
  have tests := h.andE₂
  change Γ ⊢[PRAAx] distanceBounded (total V m i) (observed T i) one (num 8)
  ipra_elim tests at i with [hi]

theorem at_hankel (U V T m R S i j : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison U V T m (m+m) R S)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix (samples U m (m+m)) m) i j ≐ embed (trace T (i+j)) := by
  have b : Γ ⊢[PRAAx] lt (i+j) (m+m) := by ipra_le sl hi + sl (le_of_lt hj)
  exact (TerminalTraceRecovery.at_matrix _ _ _ _ hi hj).eqTrans
    (embed_congr (integerCode_congr (read U V T m _ R S _ hr h (le_refl _) b)))

theorem at_modulus (U V T m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison U V T m (m+m) R S)
    (rank : Γ ⊢[PRAAx] nonsingular (samples U m (m+m)) m) (hi : Γ ⊢[PRAAx] lt i m) :
    let A := samples U m (m+m)
    Γ ⊢[PRAAx] cell (moments A (modulus A m) m) i zero ≐ embed (negative (trace T (i+m))) := by
  intro A
  have b : Γ ⊢[PRAAx] lt (i+m) (m+m) := by ipra_le sl hi
  have e := integerCode_congr (read U V T m _ R S _ hr h (le_refl _) b)
  refine (TerminalTraceRecovery.at_modulus A m i rank hi).eqTrans (embed_congr ?_)
  ipra_congr (negative (var 0) : PTm 1) with [e] using [trace]

private theorem rescale (D : PTm n) (a b : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] embed (normalize a D) ≐ embed (normalize b D) := by
  have hb : Γ ⊢[PRAAx] RationalArithmetic.represents (normalize b D) a D := by
    apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_eq e,← ZT.toZ_mul]
    exact ZT.toZ_eq (normalize_preserves_value b D hD)
  exact canonical_unique _ _ _ _ (embed_canonical _) (embed_canonical _) hD
    (embed_from_representation _ _ _ (normalize_preserves_value a D hD))
    (embed_from_representation _ _ _ hb)

theorem at_polynomial (A U V T D m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] comparison U V T m m R S)
    (rank : Γ ⊢[PRAAx] nonsingular A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments A (polynomial A (samples U m m) D m) m) i zero ≐
      embed (normalize (signed T i) D) :=
  (TerminalTraceRecovery.at_polynomial _ _ _ _ _ rank hi).eqTrans
    (rescale _ _ _ hD (read U V T m m R S i hr h (le_add_right m m) hi))

#print axioms at_hankel
#print axioms at_modulus
#print axioms at_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceClock
