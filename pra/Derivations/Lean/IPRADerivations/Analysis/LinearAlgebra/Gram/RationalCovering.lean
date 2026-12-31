import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoveringStep

/-! # A rational lattice covering bound in iPRA

Given a positive definite form G of dimension m, a rational column x
and a positive integer C with C G⁻¹ integral, compute an integral column
z of squared distance at most 2m(m+1)C. The algorithm itself uses only
G, m and x. The downward projection and the upward rounding are the
backward and forward passes of parameter-changing primitive recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalCovering

open_ipra
open LeanProofs.IPRA.Foundations.DemandRecursion (V_zero V_succ appF)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalProjectionDual (metric subst_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G N m K C : PTm n}

def start : PTm 2 := zeroMat zero one
def restore : PTm 4 := rise (succ (var 0)) (var 1) (var 2)
def output (N K t : PTm n) := Foundations.DemandRecursion.V demand start restore N K t zero
def approximate (G m x : PTm n) := output m (pairT G x) m

def covers (G m x z C : PTm n) :=
  integerRect z m one ⋏ rationalLE (quadForm G (matSub x z m one) m) (natCode (cost m C))

ipra_subst output [Foundations.DemandRecursion.subst_V]
ipra_subst approximate [subst_output]
ipra_subst covers [subst_integerRect,subst_rationalLE,subst_quadForm,subst_matSub,
  subst_natCode,subst_cost]

theorem output_zero (N K : PTm n) : Γ ⊢[PRAAx] output N K zero ≐ zeroMat zero one := by
  simpa only [output,start,inst2,subst_zeroMat,PTm.subst_zero,one,PTm.subst_succ] using
    V_zero (Γ := Γ) demand start restore N K zero

theorem output_succ (N K t : PTm n) :
    Γ ⊢[PRAAx] output N K (succ t) ≐ rise (succ t) (state N K (succ t)) (output N K t) := by
  simpa only [output,state,restore,appF,subst_rise,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    V_succ (Γ := Γ) demand start restore N K t zero

theorem output_within (t : PTm n) (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric (fstT K) N C) :
    Γ ⊢[PRAAx] le t N ⟶ within t (state N K t) (output N K t) (cost t C) := by
  ipra_binduct t using [subst_within,subst_state,subst_output,subst_cost]
  · ipra_rw [output_zero] using [subst_within]
    exact .impI (within_zero _ _)
  · ipra_step [ih] with [hc,g] using [subst_metric,subst_within,subst_state,subst_output,subst_cost]
    ipra_enter [hi] with [ih,hc,g]
    have prev := ih.impE (le_trans (le_succ_self _) hi)
    ipra_rw [state_step _ hi] at prev using [subst_within]
    ipra_rw [output_succ] using [subst_within]
    exact rise_within hc (state_metric hc g hi) prev

theorem covering (x : PTm n) (hc : Γ ⊢[PRAAx] le one C) (g : Γ ⊢[PRAAx] metric G m C) :
    Γ ⊢[PRAAx] covers G m x (approximate G m x) C := by
  have init : Γ ⊢[PRAAx] metric (fstT (pairT G x)) m C := by
    ipra_rw [fst_pair] using [subst_metric]
    exact g
  have out := (output_within m hc init).impE (le_refl m)
  ipra_rw [final_state] at out using [subst_within]
  unfold within at out
  ipra_rw [fst_pair,snd_pair] at out using [subst_integerRect,subst_rationalLE,
    subst_quadForm,subst_matSub,subst_natCode]
  exact out

theorem covering_closed (G m x C : PTm n) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ n
      (le one C ⟶ metric G m C ⟶ covers G m x (approximate G m x) C) := by
  refine closeUniv n ?_
  ipra_enter [hc,g]
  exact covering x hc g

#print axioms subst_approximate
#print axioms output_within
#print axioms covering
#print axioms covering_closed

end LeanProofs.IPRA.Analysis.RationalCovering
