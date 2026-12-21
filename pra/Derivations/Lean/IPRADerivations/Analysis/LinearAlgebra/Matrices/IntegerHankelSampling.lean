import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelRecovery
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalMomentSamples
import IPRADerivations.Core.PredecessorBounds

/-! # Hankel reconstruction from approximate weighted power sums

The same denominator works for all exponents below 2m. The recovered
integer prefix determines the matrix and its recurrence column. A list
of nodes can be reused with different weights for each source value.
-/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.Analysis.IntegerHankelSampling

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalMomentSamples (samples total close exact_trace mesh)
open IntegerHankel (signed trace)
open IntegerHankelRecovery (nonsingular matrix moments modulus polynomial)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode_congr normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)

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
  have h1 := pw_le_pw_exp hr (le_trans (Common.predecessor_le i) h)
  have h2 := pw_le_pw_exp hr h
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

/-- The recovered moments agree on the prefix used by both
`IntegerHankel.same_hankel` and `IntegerHankel.same_tail`. -/
theorem sampled_prefix (U V T m R S : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison U V T m (m+m) R S) :
    Γ ⊢[PRAAx] IntegerHankel.extendsTrace (samples U m (m+m)) T m := by
  unfold IntegerHankel.extendsTrace
  ipra_enter [hi] with [hr, h] using
    [subst_comparison, IntegerHankel.subst_trace, GaussianRationalMomentSamples.subst_samples]
  ipra_scope i _ _ shifting [U,V,T,m,R,S]
  exact integerCode_congr (read U' V' T' m' (m'+m') R' S' i hr h (le_refl _) hi)

theorem at_hankel (U V T m R S i j : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison U V T m (m+m) R S)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix (samples U m (m+m)) m) i j ≐ embed (trace T (i+j)) := by
  have b : Γ ⊢[PRAAx] lt (i+j) (m+m) := by ipra_le sl hi + sl (le_of_lt hj)
  exact (IntegerHankelRecovery.at_matrix _ _ _ _ hi hj).eqTrans
    (embed_congr (IntegerHankel.extend_at (sampled_prefix U V T m R S hr h) b))

theorem at_modulus (U V T m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison U V T m (m+m) R S)
    (rank : Γ ⊢[PRAAx] nonsingular (samples U m (m+m)) m) (hi : Γ ⊢[PRAAx] lt i m) :
    let A := samples U m (m+m)
    Γ ⊢[PRAAx] cell (moments A (modulus A m) m) i zero ≐ embed (negative (trace T (i+m))) := by
  intro A
  have b : Γ ⊢[PRAAx] lt (i+m) (m+m) := by ipra_le sl hi
  have e := IntegerHankel.extend_at (sampled_prefix U V T m R S hr h) b
  exact (IntegerHankelRecovery.at_modulus A m i rank hi).eqTrans
    (embed_congr (RationalAlgebra.negative_congr e))

theorem at_polynomial (A U V T D m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] comparison U V T m m R S)
    (rank : Γ ⊢[PRAAx] nonsingular A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments A (polynomial A (samples U m m) D m) m) i zero ≐
      embed (normalize (signed T i) D) := by
  refine (IntegerHankelRecovery.at_polynomial A (samples U m m) D m i rank hi).eqTrans (embed_congr ?_)
  have e := read U V T m m R S i hr h (le_add_right m m) hi
  refine RationalFiniteSum.canonical_equal _ _ (signed (samples U m m) i) (signed T i) D D
    (normalize_well_formed _ D hD) (normalize_well_formed _ D hD)
    (normalize_preserves_value _ D hD) (normalize_preserves_value _ D hD) hD hD ?_
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_eq e, ← ZT.toZ_mul]

#print axioms sampled_prefix
#print axioms at_hankel
#print axioms at_modulus
#print axioms at_polynomial

end LeanProofs.IPRA.Analysis.IntegerHankelSampling

namespace LeanProofs.IPRA.Analysis.IntegerHankelGenerator

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMomentSamples (samples)
open IntegerHankel (trace signed)
open IntegerHankelRecovery (nonsingular moments modulus polynomial)
open IntegerHankelSampling (comparison observed)
open IntegerHankel (extendsTrace)
open RationalGaussianEmbedding (embed_congr)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pureBody : PTm 2 := pairT (entry (var 1) (var 0)) qone
def pure (A m : PTm n) := sequence pureBody m A

def labelBody : PTm 2 :=
  pairT (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))
def labels (A U m : PTm n) := sequence labelBody m (pairT A (sndT U))

def powers (A m : PTm n) := samples (pure A m) m (m+m)
def traces (A U m : PTm n) := samples (labels A U m) m m
def regular (A m : PTm n) := nonsingular (powers A m) m

def relation (A m : PTm n) := modulus (powers A m) m
def element (A m U : PTm n) := polynomial (powers A m) (traces A U m) (fstT U) m

ipra_subst pure
ipra_subst labels
ipra_subst powers
ipra_subst traces
ipra_subst regular
ipra_subst relation
ipra_subst element

theorem pure_at (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (pure A m) i ≐ pairT (entry A i) qone := by
  ipra_seq hi [pureBody]

theorem label_at (A U m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (labels A U m) i ≐ pairT (entry A i) (entry (sndT U) i) := by
  ipra_seq hi [labelBody]

theorem element_length (A m U : PTm n) : Γ ⊢[PRAAx] length (element A m U) ≐ m :=
  sequence_length _ _ _

theorem relation_length (A m : PTm n) : Γ ⊢[PRAAx] length (relation A m) ≐ m :=
  sequence_length _ _ _

theorem generator_extends (A V T m R S : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison (pure A m) V T m (m+m) R S) :
    Γ ⊢[PRAAx] extendsTrace (powers A m) T m :=
  IntegerHankelSampling.sampled_prefix _ _ _ _ _ _ hr h

theorem transfer_rank (A V U m R S : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hu : Γ ⊢[PRAAx] regular A m)
    (hc : Γ ⊢[PRAAx] comparison (pure A m) V U m (m+m) R S) :
    Γ ⊢[PRAAx] nonsingular U m :=
  RationalFirstColumnSolver.regular_congr
    (IntegerHankel.same_hankel _ _ _ (generator_extends A V U m R S hr hc)) hu

theorem read (A B T m H i : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (m+m))
    (h : Γ ⊢[PRAAx] comparison (pure A m) (pure B m) T m (m+m) H one) :
    Γ ⊢[PRAAx] observed T i ≐ embed (trace (powers A m) i) := by
  have e := generator_extends A _ _ _ _ _ hH h
  exact embed_congr ((RationalSignedInteger.normalize_one _).eqTrans (IntegerHankel.extend_at e hi).eqSymm)

theorem relation_moment (A V T m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison (pure A m) V T m (m+m) R S)
    (rank : Γ ⊢[PRAAx] regular A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments (powers A m) (relation A m) m) i zero ≐
      embed (negative (trace T (i+m))) :=
  IntegerHankelSampling.at_modulus _ _ _ _ _ _ _ hr h rank hi

theorem element_moment (A U V T m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hD : Γ ⊢[PRAAx] le one (fstT U))
    (h : Γ ⊢[PRAAx] comparison (labels A U m) V T m m R S)
    (rank : Γ ⊢[PRAAx] regular A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments (powers A m) (element A m U) m) i zero ≐
      embed (normalize (signed T i) (fstT U)) :=
  IntegerHankelSampling.at_polynomial _ _ _ _ _ _ _ _ _ hr hD h rank hi

#print axioms relation_moment
#print axioms element_moment

end LeanProofs.IPRA.Analysis.IntegerHankelGenerator
