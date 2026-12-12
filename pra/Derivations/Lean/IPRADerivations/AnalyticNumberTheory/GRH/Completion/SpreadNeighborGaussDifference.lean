import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborConductorLoss
import IPRADerivations.Foundations.RuntimePermutationInvolution

/-! Complete quadratic sums can be estimated by differencing on the
residue box. For a fixed point i the shift h ↦ T(h,i) only needs a
bounded left inverse. This formulation permits digitwise translation
in several coordinates. No cyclic group on the flattened indices is
assumed. The argument works first for natural entries, before combining
the four parts of a Gaussian weight. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse
  sum_reindex_left_inverse involutionMappedBody involution_mapped_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translations (T V : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    boundedLeftInverse T V (Syn.shift N) (pairT (var 0) (Syn.shift x)))

def product (T A B : PTm 2) : PTm 3 :=
  inst2 A (var 0) (var 2) *
    inst2 B (inst2 T (var 1) (pairT (var 0) (var 2))) (var 2)

def shifted (T A B : PTm 2) := pB (product T A B)

ipra_subst translations [subst_boundedLeftInverse,Syn.subst_shift,Syn.shift_subst]

theorem product_at (T A B : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (product T A B) i j x ≐
      inst2 A i x * inst2 B (inst2 T j (pairT i x)) x := by
  ipra_eval [product]

theorem at_shift (T A B : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (product T A B)) i (pairT j x) ≐
      inst2 A i x * inst2 B (inst2 T j (pairT i x)) x := by
  rw [inst2_colB]
  exact (congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (product_at _ _ _ _ _ _)

private def read (B : PTm 2) : PTm 2 := inst2 B (var 0) (sndT (var 1))

private theorem read_at (B : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (read B) j (pairT i x) ≐ inst2 B j x := by
  ipra_eval [read]
  exact congrInst2 B (.eqRefl _) (snd_pair i x)

theorem at_point (T V A B : PTm 2) (i N x : PTm n)
    (h : Γ ⊢[PRAAx] boundedLeftInverse T V N (pairT i x)) :
    Γ ⊢[PRAAx] inst2 (oB (product T A B)) i (pairT N x) ≐
      inst2 A i x * ap2 (sumF B) N x := by
  have perm := sum_reindex_left_inverse (read B) T V _ _ h
  have forget : Γ ⊢[PRAAx] ap2 (sumF (read B)) N (pairT i x) ≐ ap2 (sumF B) N x := by
    apply sum_congr_bounded
    ipra_enter [_hj]
    exact read_at _ _ _ _
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (perm.eqTrans forget)))
  apply sum_scale_bounded
  ipra_enter [_hj]
  rw [inst2_rowB,involution_mapped_at]
  ipra_rw [fst_pair,snd_pair,read_at]
  exact product_at _ _ _ _ _ _

theorem difference (T V A B : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] translations T V N x) :
    Γ ⊢[PRAAx] ap2 (sumF (shifted T A B)) N (pairT N x) ≐
      ap2 (sumF A) N x * ap2 (sumF B) N x := by
  refine (fubini (product T A B) N N x).eqSymm.eqTrans
    (Prf.eqTrans ?_ (mul_comm _ _))
  apply sum_scale_bounded
  ipra_enter [hi]
  exact (at_point T V A B _ _ _ (h.allOpen.wk.impE hi)).eqTrans (mul_comm _ _)

#print axioms difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
