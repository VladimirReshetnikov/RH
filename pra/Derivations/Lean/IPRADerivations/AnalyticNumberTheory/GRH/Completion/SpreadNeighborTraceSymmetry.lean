import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSquareShell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRealSymmetric

/-! Literal symmetry of the trace tables of a program.
The Gauss sum modules assume, for a program T of trace tables, that
every table trace T t x with t < f agrees with its transpose on the
square of size d. The three definitions axis, traceAxis and
selfAdjoint below repeat that hypothesis with the bodies it has in
SpreadNeighborGaussSymmetric. It holds when every table is
self-adjoint and real. A table equal to a transport X* S X of a real
self-adjoint table S by a real table X is self-adjoint and real, and
an integral table is real. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceSymmetry

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadMatrixTrace (same subst_same flip)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborPullAdjoint (self_adjoint_of_pull)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborIntegral (integral integer subst_integral subst_integer integralRow)
open SpreadRealSymmetric (real subst_real realRow subst_realRow real_of_same real_pull symmetric_at
  fixed_of_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Integral tables are real -/

theorem integer_at {X N i j : PTm n} (h : Γ ⊢[PRAAx] integral X N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integer (cell X i j) := by
  have r : Γ ⊢[PRAAx] integralRow X N i := by
    ipra_elim h at i with [hi] using [integral,SpreadNeighborIntegral.subst_integralRow]
  ipra_elim r at j with [hj] using [integralRow,subst_integer,subst_cell]

/-- An integral square table is fixed by conjugation entry by entry. -/
theorem real_of_integral {X N : PTm n} (h : Γ ⊢[PRAAx] integral X N) :
    Γ ⊢[PRAAx] real X N N := by
  unfold real
  ipra_enter [hi] with [h] using [subst_integral,subst_realRow]
  unfold realRow
  ipra_enter [hj] with [hi,h] using [subst_integral]
  exact fixed_of_embed (integer_at h hi hj)

/-! ### One table -/

/-- A table equal to the transport of a real self-adjoint table by a real table is
self-adjoint and real. -/
theorem table_of_pull {S X A d : PTm n}
    (hs : Γ ⊢[PRAAx] same (adjoint S d d) S d d) (hS : Γ ⊢[PRAAx] real S d d)
    (hX : Γ ⊢[PRAAx] real X d d) (e : Γ ⊢[PRAAx] same (pull S X d) A d d) :
    Γ ⊢[PRAAx] same (adjoint A d d) A d d ⋏ real A d d :=
  .andI (self_adjoint_of_pull hs e) (real_of_same (flip e) (real_pull hS hX))

/-- Row `j` and column `j` of `A` agree on the first `d` entries. -/
def axis (A d j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    cell (Syn.shift A) (Syn.shift j) (var 0) ≐ cell (Syn.shift A) (var 0) (Syn.shift j))

ipra_subst axis [subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem axis_of_symmetric {A d j : PTm n} (hs : Γ ⊢[PRAAx] same (adjoint A d d) A d d)
    (hr : Γ ⊢[PRAAx] real A d d) (hj : Γ ⊢[PRAAx] lt j d) : Γ ⊢[PRAAx] axis A d j := by
  unfold axis
  ipra_enter [hi] with [hs,hr,hj] using [subst_same,subst_adjoint,subst_real,subst_cell]
  exact symmetric_at hs hr hi hj

/-! ### All tables of a program -/

def traceAxis (T : PTm 2) (d f j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    axis (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift j))

def selfAdjoint (T : PTm 2) (d f x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ traceAxis T (Syn.shift d) (Syn.shift f) (var 0) (Syn.shift x))

/-- Every trace table with index below `f` is self-adjoint and real on the square of size `d`. -/
def tables (T : PTm 2) (d f x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    (same (adjoint (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift d))
        (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift d) ⋏
      real (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift d)))

ipra_subst traceAxis [subst_trace,subst_axis,Syn.subst_shift,Syn.shift_subst]
ipra_subst selfAdjoint [subst_traceAxis,Syn.subst_shift,Syn.shift_subst]
ipra_subst tables [subst_trace,subst_same,subst_adjoint,subst_real,Syn.subst_shift,Syn.shift_subst]

theorem tables_at {T : PTm 2} {d f x t : PTm n} (h : Γ ⊢[PRAAx] tables T d f x)
    (ht : Γ ⊢[PRAAx] lt t f) :
    Γ ⊢[PRAAx] same (adjoint (trace T t x) d d) (trace T t x) d d ⋏ real (trace T t x) d d := by
  ipra_elim h at t with [ht] using [tables,subst_trace,subst_same,subst_adjoint,subst_real]

/-- If every trace table is self-adjoint and real, every table agrees with its transpose. -/
theorem self_adjoint_of_tables (T : PTm 2) (d f x : PTm n) (h : Γ ⊢[PRAAx] tables T d f x) :
    Γ ⊢[PRAAx] selfAdjoint T d f x := by
  unfold selfAdjoint
  ipra_enter [hj] with [h] using [subst_tables,subst_traceAxis]
  unfold traceAxis
  ipra_enter [ht] with [hj,h] using [subst_tables,subst_axis,subst_trace]
  have e := tables_at h ht
  exact axis_of_symmetric e.andE₁ e.andE₂ hj

/-! ### Tables transported from one reference table -/

/-- Every trace table with index below `f` is the transport of `S` by an integral table
`X t y`. -/
def pulled (T X : PTm 2) (S d f x y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    (integral (inst2 X (var 0) (Syn.shift y)) (Syn.shift d) ⋏
      same (pull (Syn.shift S) (inst2 X (var 0) (Syn.shift y)) (Syn.shift d))
        (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift d)))

ipra_subst pulled [subst_trace,subst_same,subst_integral,SpreadNeighborTraceForm.subst_pull,
  Syn.subst_shift,Syn.shift_subst]

theorem pulled_at {T X : PTm 2} {S d f x y t : PTm n} (h : Γ ⊢[PRAAx] pulled T X S d f x y)
    (ht : Γ ⊢[PRAAx] lt t f) :
    Γ ⊢[PRAAx] integral (inst2 X t y) d ⋏ same (pull S (inst2 X t y) d) (trace T t x) d d := by
  ipra_elim h at t with [ht] using [pulled,subst_trace,subst_same,subst_integral,
    SpreadNeighborTraceForm.subst_pull]

/-- Transports of one real self-adjoint table by integral tables are self-adjoint and real. -/
theorem tables_of_pulled (T X : PTm 2) (S d f x y : PTm n)
    (hs : Γ ⊢[PRAAx] same (adjoint S d d) S d d) (hS : Γ ⊢[PRAAx] real S d d)
    (h : Γ ⊢[PRAAx] pulled T X S d f x y) : Γ ⊢[PRAAx] tables T d f x := by
  unfold tables
  ipra_enter [ht] with [hs,hS,h] using [subst_pulled,subst_same,subst_adjoint,subst_real,subst_trace]
  have e := pulled_at h ht
  exact table_of_pull hs hS (real_of_integral e.andE₁) e.andE₂

/-- Hence every such table agrees with its transpose. -/
theorem self_adjoint_of_pulled (T X : PTm 2) (S d f x y : PTm n)
    (hs : Γ ⊢[PRAAx] same (adjoint S d d) S d d) (hS : Γ ⊢[PRAAx] real S d d)
    (h : Γ ⊢[PRAAx] pulled T X S d f x y) : Γ ⊢[PRAAx] selfAdjoint T d f x :=
  self_adjoint_of_tables T d f x (tables_of_pulled T X S d f x y hs hS h)

#print axioms real_of_integral
#print axioms table_of_pull
#print axioms self_adjoint_of_tables
#print axioms self_adjoint_of_pulled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceSymmetry
