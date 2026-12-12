import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackWeighted

/-! Compute probes from a simultaneous completion. Its determinant
is independent of the conductor. A selected unit digit of the
frequency determines which component gives the normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

def ready (T : PTm 2) (C : PTm 3) (q d m f z b t : PTm n) :=
  lt t f ⋏ coprime (digit q b t) q ⋏ le (f*m) d ⋏
    integral (stack T C d m f z) d ⋏ coprime (disc (stack T C d m f z) d q) q

def prepared (A : System) (C : PTm 3) (m t x : PTm n) :=
  ready A.T C (inst1 A.q x) (inst1 A.d x) m (inst1 A.f x) (inst1 A.z x) (inst1 A.r x) t

def probes (A : System) (C : PTm 3) (M U : PTm 1) : PTm 2 :=
  let x := var 1
  let q := inst1 A.q x
  let m := inst1 M x
  let t := inst1 U x
  let d := inst1 A.d x
  word (stack A.T C d m (inst1 A.f x) (inst1 A.z x)) d q (scale q (inst1 A.r x) t) (t*m+var 0)

ipra_subst ready [subst_digit,subst_coprime,subst_integral,subst_stack,subst_disc]
ipra_subst prepared [subst_ready]

theorem probes_at (A : System) (C : PTm 3) (M U : PTm 1) (x i : PTm n) :
    let q := inst1 A.q x
    let m := inst1 M x
    let t := inst1 U x
    let d := inst1 A.d x
    inst2 (probes A C M U) i x =
      word (stack A.T C d m (inst1 A.f x) (inst1 A.z x)) d q (scale q (inst1 A.r x) t) (t*m+i) := by
  dsimp only
  change Syn.subst ![i,x] (probes A C M U) = _
  simp only [probes,subst_word,subst_stack,subst_scale,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,PTm.subst_add]

theorem response_at (A : System) (C : PTm 3) (M U : PTm 1) (x i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (h : Γ ⊢[PRAAx] prepared A C (inst1 M x) (inst1 U x) x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 M x)) (hj : Γ ⊢[PRAAx] lt j (inst1 M x)) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] rem (Doubled.ordinary A (probes A C M U) i j x) q ≐ rem (factor q * eqb i j) q := by
  dsimp only
  unfold Doubled.ordinary
  rw [probes_at]
  unfold prepared ready at h
  ipra_rcases h as ⟨ht,unit,room,integers,cop⟩
  exact (selected _ _ _ _ _ _ _ _ _ _ _ _ hq room ht hi hj integers cop).eqTrans
    (normalize _ _ _ _ hq unit)

theorem implemented (A : System) (C : PTm 3) (M U : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (h : Γ ⊢[PRAAx] prepared A C (inst1 M x) (inst1 U x) x) :
    Γ ⊢[PRAAx] responses A (probes A C M U) (inst1 M x) x := by
  unfold responses
  ipra_enter [hi] with [hq,h] using [subst_inst1,System.subst_size,subst_prepared,subst_reply]
  refine .andI ?_ ?_
  · rw [probes_at]
    exact bounded _ _ _ _ _ hq
  unfold reply
  ipra_enter [hj] with [hi,hq,h] using [subst_factor,subst_inst1,subst_prepared,Doubled.subst_ordinary]
  exact response_at A C M U _ _ _ hq h hi hj

end Stack

end Cofactor

#print axioms Cofactor.Stack.implemented

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
