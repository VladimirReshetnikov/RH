import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrimitiveResponse

/-! A single completion supports every primitive frequency
modulo a composite conductor. The number of probes, their
bounds and the output normalization coincide with those
in the one-unit-digit construction. -/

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
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open PowerResidue (bC bS bT)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

namespace BezoutWord

def ready (T : PTm 2) (C : PTm 3) (q d m f z b : PTm n) :=
  primitive q b f ⋏ le (f*m) d ⋏
    integral (stack T C d m f z) d ⋏ coprime (disc (stack T C d m f z) d q) q

def prepared (A : System) (C : PTm 3) (m x : PTm n) :=
  ready A.T C (inst1 A.q x) (inst1 A.d x) m (inst1 A.f x) (inst1 A.z x) (inst1 A.r x)

def probes (A : System) (C : PTm 3) (M : PTm 1) : PTm 2 :=
  let x := var 1
  let q := inst1 A.q x
  let m := inst1 M x
  let d := inst1 A.d x
  folded (stack A.T C d m (inst1 A.f x) (inst1 A.z x)) d m q (inst1 A.r x) (var 0) (inst1 A.f x)

ipra_subst ready [subst_primitive,subst_coprime,subst_integral,subst_stack,subst_disc]
ipra_subst prepared [subst_ready]

theorem probes_at (A : System) (C : PTm 3) (M : PTm 1) (x i : PTm n) :
    let q := inst1 A.q x
    let m := inst1 M x
    let d := inst1 A.d x
    inst2 (probes A C M) i x =
      folded (stack A.T C d m (inst1 A.f x) (inst1 A.z x)) d m q (inst1 A.r x) i (inst1 A.f x) := by
  dsimp only
  change Syn.subst ![i,x] (probes A C M) = _
  simp only [probes,subst_folded,subst_stack,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem response_at (A : System) (C : PTm 3) (M : PTm 1) (x i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (h : Γ ⊢[PRAAx] prepared A C (inst1 M x) x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 M x)) (hj : Γ ⊢[PRAAx] lt j (inst1 M x)) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] rem (Doubled.ordinary A (probes A C M) i j x) q ≐ rem (factor q * eqb i j) q := by
  dsimp only
  unfold Doubled.ordinary
  rw [probes_at]
  unfold prepared ready at h
  ipra_rcases h as ⟨prim,room,integers,cop⟩
  have e := (prefix_response A.T C _ _ _ _ _ (inst1 A.r x) _ _ (inst1 A.f x) hq room hi hj integers cop).impE (le_refl _)
  unfold response at e
  unfold primitive at prim
  exact e.eqTrans (congrAp2 remF ((congrMul (.eqRefl _) prim).eqTrans (Common.mul_one_right _))
    (.eqRefl _))

theorem implemented (A : System) (C : PTm 3) (M : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (h : Γ ⊢[PRAAx] prepared A C (inst1 M x) x) :
    Γ ⊢[PRAAx] responses A (probes A C M) (inst1 M x) x := by
  unfold responses
  ipra_enter [hi] with [hq,h] using [subst_inst1,System.subst_size,subst_prepared,subst_reply]
  refine .andI ?_ ?_
  · rw [probes_at]
    exact word_bound _ _ _ _ _ _ _ hq
  unfold reply
  ipra_enter [hj] with [hi,hq,h] using [subst_factor,subst_inst1,subst_prepared,Doubled.subst_ordinary]
  exact response_at A C M _ _ _ hq h hi hj

end BezoutWord

end Stack

end Cofactor

#print axioms Cofactor.Stack.BezoutWord.implemented

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
