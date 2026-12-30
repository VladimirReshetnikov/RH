import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxSupport
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceCongruence
import IPRADerivations.Combinatorics.SignedBoxInputColumns

/-! # Support of a signed coefficient array before encoding

The input consists of two consecutive rectangular blocks of
signed coefficients. Test both congruences on their original
rows. Any word representing the array passes exactly when
these tests succeed, independently of the radius. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra


open LeanProofs.IPRA.Combinatorics.SignedBoxGrid
  (column readArgs subst_readArgs readColumn recoverColumn)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell
  (represents subst_represents shell encode encode_represents)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (check subst_check check_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowTest (f : ZB) (L N P r x j : PTm n) :=
  check traceKernel (readColumn f false) (readColumn f true) N P r (readArgs L N x j)

def admissible (f : ZB) (L N P r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ le one
    (rowTest f (Syn.shift L) (Syn.shift N) (Syn.shift P) (Syn.shift r) (Syn.shift x) (var 0)))

ipra_subst rowTest [subst_check,subst_readArgs]
ipra_subst admissible [Syn.shift_subst,Syn.subst_shift,subst_rowTest]

theorem admissible_at (f : ZB) (L N P r x j : PTm n)
    (h : Γ ⊢[PRAAx] admissible f L N P r x) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le one (rowTest f L N P r x j) := by
  unfold admissible at h
  ipra_elim h at j with [hj] using [subst_rowTest]

theorem admissible_of_accepts (f : ZB) (L N P r x s w : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] represents f (L*N) x s w)
    (h : Γ ⊢[PRAAx] le one (accepts L N P r s w)) :
    Γ ⊢[PRAAx] admissible f L N P r x := by
  unfold admissible
  ipra_enter [hj] with [hp,e,h] using [subst_represents,subst_accepts]
  exact check_congr traceKernel (column false) (column true) (readColumn f false)
    (readColumn f true) _ _ _ _ _ hp (recoverColumn f false _ _ _ _ _ _ e hj)
    (recoverColumn f true _ _ _ _ _ _ e hj) (passes_at _ _ _ _ _ _ _ h hj)

theorem accepts_of_admissible (f : ZB) (L N P r x s w : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] represents f (L*N) x s w)
    (h : Γ ⊢[PRAAx] admissible f L N P r x) :
    Γ ⊢[PRAAx] le one (accepts L N P r s w) := by
  refine accepts_of_all L N P r s w ?_
  ipra_enter [hj] with [hp,e] using [subst_represents]
  exact check_congr traceKernel (readColumn f false) (readColumn f true) (column false)
    (column true) _ _ _ _ _ hp (ZB.sameOn_symm (recoverColumn f false _ _ _ _ _ _ e hj))
    (ZB.sameOn_symm (recoverColumn f true _ _ _ _ _ _ e hj)) h.allImpOpen

theorem accepts_encode (f : ZB) (L N P r x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] admissible f L N P r x) :
    Γ ⊢[PRAAx] le one (accepts L N P r (shell f (L*N) x) (encode f (L*N) x)) :=
  accepts_of_admissible f L N P r x _ _ hp (encode_represents f (L*N) x) h

#print axioms admissible_at
#print axioms admissible_of_accepts
#print axioms accepts_of_admissible
#print axioms accepts_encode

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
