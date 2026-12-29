import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # Prime-power precision of the trace of a rational matrix

The trace inherits any common valuation bound on the entries.
In particular it respects matrix congruence. Testing its distance
from zero and from the trace of a scalar matrix certifies that a
scaled projector has nonzero, proper image at the given precision. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (subtract subtract_congr rationalEq_of_eq)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matTrace matTrace_sub matTrace_scale matTrace_id
  diagSumBody inst2_diagSumBody)
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal sum_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B m k c : PTm n} {s : ZT n}

theorem trace_bound (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] bound p A m m s) :
    Γ ⊢[PRAAx] atLeast p s (matTrace A m) := by
  refine sum_floor diagSumBody _ _ _ _ hp ?_
  simp only [inst2_diagSumBody]
  ipra_enter [hi] with [h] using [subst_bound,subst_atLeast,subst_cell]
  exact cell_bound h hi hi

theorem trace_modAt (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] modAt p k A B m m) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (subtract (matTrace A m) (matTrace B m)) :=
  floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matTrace_sub _ _ _).eqSymm) (trace_bound hp h)

theorem trace_scalar (c m : PTm n) :
    Γ ⊢[PRAAx] matTrace (scaleMat (natCode c) (identityMat m) m m) m ≐ natCode (c*m) :=
  ipra_chain [matTrace_scale _ _ _,multiply_congr (.eqRefl _) (matTrace_id m),natCode_multiply c m]

theorem trace_nontrivial (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat k) (matTrace A m)))
    (neq : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat k) (subtract (matTrace A m) (natCode (c*m))))) :
    Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat k)) ⋏
      neg (modAt p k A (scaleMat (natCode c) (identityMat m) m m) m m) := by
  refine .andI (.impI (nz.wk.impE (trace_bound hp.wk .hyp0))) (.impI (neq.wk.impE ?_))
  exact floor_of_equal _ _ _ _ hp.wk
    (rationalEq_of_eq (subtract_congr (.eqRefl _) (trace_scalar c m).eqSymm)) (trace_modAt hp.wk .hyp0)

#print axioms trace_bound
#print axioms trace_modAt
#print axioms trace_scalar
#print axioms trace_nontrivial

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
