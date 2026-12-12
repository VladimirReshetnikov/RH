import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinNamed
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Summing distances with a harmonic majorant. The initial b nodes
and each successive dyadic block cost at most C/U. Thus refining
the mesh does not change the bound over the same interval. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialBlocks

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2)

def rows (N x b C U : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift x))
      (Syn.shift C) ((Syn.shift b+var 0)*Syn.shift U))

ipra_subst rows [Syn.shift_subst,Syn.subst_shift]

theorem head (N x b C U : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hU : Γ ⊢[PRAAx] le one U)
    (fit : Γ ⊢[PRAAx] le b N) (h : Γ ⊢[PRAAx] rows f g N x b C U) :
    Γ ⊢[PRAAx] distanceBounded (sum f b x) (sum g b x) C U := by
  refine distance_radius_mono _ _ (b*C) (b*U) _ _ (Common.one_le_mul _ _ hb hU) hU (by ipra_le!) ?_
  ipra_qsum_dist C (b*U) [hi] with [hb,hU,h,fit]
  have hj := le_trans hi fit
  ipra_specialize h at (var 0) as row with [hj] using [rows]
  exact distance_radius_mono_den (Common.one_le_mul _ _ hb hU)
    (mul_le_mul_right _ (le_add_right _ _)) row

theorem block (N M x b C U : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hU : Γ ⊢[PRAAx] le one U)
    (fit : Γ ⊢[PRAAx] le (M+M) N) (h : Γ ⊢[PRAAx] rows f g N x b C U) :
    Γ ⊢[PRAAx] distanceBounded (sum (offB f) M (pairT M x)) (sum (offB g) M (pairT M x)) C U := by
  refine distance_radius_mono _ _ (M*C) (M*U) _ _ (Common.one_le_mul _ _ hM hU) hU (by ipra_le!) ?_
  ipra_qsum_dist C (M*U) [hi] with [hM,hU,h,fit]
  ipra_scope i sh Δ shifting [N,M,x,b,U]
  have hj : Δ ⊢[PRAAx] lt (M'+i) N' :=
    le_trans (le_congr (add_succ M' i) (.eqRefl _) (add_le_add_left M' hi)) fit
  ipra_specialize h at (M'+i) as row with [hj] using [rows]
  have small : Δ ⊢[PRAAx] le M' (b'+(M'+i)) := by ipra_le!
  exact distance_radius_mono_den (Common.one_le_mul _ _ hM hU)
    (mul_le_mul_right U' small) row

theorem dyadic (L x b C U : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hU : Γ ⊢[PRAAx] le one U)
    (h : Γ ⊢[PRAAx] rows f g (unit L*b) x b C U) :
    Γ ⊢[PRAAx] distanceBounded (sum f (unit L*b) x) (sum g (unit L*b) x) (succ L*C) U := by
  ipra_induct_upto L
  · have eq : Γ ⊢[PRAAx] unit zero*b ≐ b := (congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _)
    have fit : Γ ⊢[PRAAx] le b (unit L*b) := le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right b (unit_positive _))
    exact distance_congr (sum_index_congr _ eq.eqSymm (.eqRefl _)) (sum_index_congr _ eq.eqSymm (.eqRefl _))
      (one_mul _).eqSymm (.eqRefl _) (head f g _ x b C U hb hU fit h)
  · ipra_step [ih,hlt] with [hb,hU,h]
    ipra_scope k sh Δ shifting [L,x,b,C,U]
    let M := unit k*b'
    have double : Δ ⊢[PRAAx] unit (succ k)*b' ≐ M+M := by
      unfold unit
      ipra_rw [pw_succ]
      unfold M unit
      ipra_ring
    have fit := le_congr double (.eqRefl _) (mul_le_mul_right b' (unit_monotone hlt))
    have next := block f g _ M x' b' C' U' (Common.one_le_mul _ _ (unit_positive _) hb) hU fit h
    have split (t : PTm 2) := (sum_index_congr (Γ := Δ) t double (.eqRefl x')).eqTrans (GaussianRationalMatrixFiniteSums.sum_split t M M x')
    exact distance_congr (split f).eqSymm (split g).eqSymm (succ_mul _ _).eqSymm (.eqRefl _)
      (sum_distance _ _ _ _ _ _ _ hU ih next)

#print axioms block
#print axioms dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialBlocks
