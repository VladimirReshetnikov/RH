import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseColumn

/-! Reconstruct rational polynomials from one Hankel trace matrix.
For a primitive integral generator a, T stores the signed integer traces
of a^i for i < 2m. A source value v with integral D v contributes the
m signed traces of D v a^i. All systems use ascending powers internally
and return the descending order required by the monic and theta programs. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRecovery

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode sequence_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarColumnSelection (cell_congr)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode normalize)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedColumn (first equal)
open TerminalIndexedMatrix (lift mul)
open TerminalInverseColumn (read regular)
open TerminalLocalSolver (solve equation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (V i : PTm n) : ZT n := ⟨fstT (entry V i), sndT (entry V i)⟩
def trace (T i : PTm n) := integerCode (signed T i)

def hankelBody : PTm 3 := trace (var 2) (var 0 + var 1)
def hankel (T m : PTm n) := table hankelBody m m T
def nonsingular (T m : PTm n) := regular (hankel T m) m

def targetBody : PTm 3 := normalize (signed (fstT (var 2)) (var 0)) (sndT (var 2))
def target (V D m : PTm n) := table targetBody m one (pairT V D)

def tailBody : PTm 3 := negative (trace (fstT (var 2)) (var 0 + sndT (var 2)))
def tail (T m : PTm n) := table tailBody m one (pairT T m)

def recover (T R m : PTm n) := read (solve (hankel T m) R m) m
def polynomial (T V D m : PTm n) := recover T (target V D m) m
def modulus (T m : PTm n) := recover T (tail T m) m

def vectorBody : PTm 3 := entry (fstT (var 2)) (slot (sndT (var 2)) (var 0))
def vector (P m : PTm n) := table vectorBody m one (pairT P m)
def matrix (T m : PTm n) := lift (hankel T m) m
def moments (T P m : PTm n) := mul (matrix T m) (lift (vector P m) m) m

ipra_subst trace [signed,ZT.subst]
ipra_subst hankel
ipra_subst nonsingular
ipra_subst target
ipra_subst tail
ipra_subst recover
ipra_subst polynomial
ipra_subst modulus
ipra_subst vector
ipra_subst matrix
ipra_subst moments

theorem at_matrix (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix T m) i j ≐ embed (trace T (i+j)) := by
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr ?_)
  refine (table_lookup hankelBody m m T i j hi hj).eqTrans ?_
  ipra_eval [hankelBody]

theorem at_vector (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (vector P m) i zero ≐ entry P (slot m i) := by
  refine (table_lookup vectorBody m one (pairT P m) i zero hi (le_refl one)).eqTrans ?_
  ipra_eval [vectorBody]

theorem reverse (A m : PTm n) :
    Γ ⊢[PRAAx] first (lift (vector (read A m) m) m) (lift A m) m := by
  unfold first equal
  ipra_enter [hi]
  ipra_scope i sh Δ shifting [A,m]
  have hm := le_trans (Common.one_le_succ _) hi
  refine (matrix_lookup _ _ _ _ _ hi hm).eqTrans (Prf.eqTrans (embed_congr ?_) (matrix_lookup _ _ _ _ _ hi hm).eqSymm)
  have h := slot_range m' i hi
  refine (at_vector _ _ _ hi).eqTrans ((sequence_decode TerminalInverseColumn.body (x := pairT A' m') h).eqTrans ?_)
  refine Prf.eqTrans ?_ (cell_congr (.eqRefl A') (slot_complement m' i hi) (.eqRefl zero))
  ipra_eval [TerminalInverseColumn.body]

theorem solution (T R m : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] first (moments T (recover T R m) m) (lift R m) m := by
  have t : Γ ⊢[PRAAx] TerminalLocalSolver.full (hankel T m) m :=
    GaussianRationalTransposeRank.embedded _ _ h
  refine TerminalIndexedColumn.join
    (TerminalIndexedColumn.compose (matrix T m) (reverse (solve (hankel T m) R m) m)) ?_
  unfold first equal
  ipra_enter [hi] with [t]
  ipra_scope i sh Δ shifting [T,R,m]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (right_map_cell _ _ _ _ _ _ _ hi hm).eqTrans ((product_lookup _ _ _ _ _ hi hm).eqSymm.eqTrans
    ((equation (hankel T' m') R' m' i zero t hi hm).eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hm).eqSymm))

theorem at_polynomial (T V D m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments T (polynomial T V D m) m) i zero ≐ embed (normalize (signed V i) D) := by
  refine (TerminalIndexedColumn.at_first (solution T (target V D m) m h) hi).eqTrans
    ((matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqTrans (embed_congr ?_))
  refine (table_lookup targetBody m one (pairT V D) i zero hi (le_refl one)).eqTrans ?_
  ipra_eval [targetBody,signed]

theorem at_modulus (T m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments T (modulus T m) m) i zero ≐ embed (negative (trace T (i+m))) := by
  refine (TerminalIndexedColumn.at_first (solution T (tail T m) m h) hi).eqTrans
    ((matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqTrans (embed_congr ?_))
  refine (table_lookup tailBody m one (pairT T m) i zero hi (le_refl one)).eqTrans ?_
  ipra_eval [tailBody]

#print axioms at_modulus
#print axioms at_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRecovery
