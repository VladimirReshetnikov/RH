import IPRADerivations.Analysis.Logarithm.FiniteSeries.Remainders.ComplexLogarithmRemainder
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount

/-! Squared energy of a table of Gaussian integers, indexed as
the two source columns of a translate. The link approximation and
the Gaussian residual are measured on the very same masked rows. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder
  (normSq normSq_eval normSq_code re im code scale subst_scale)
open SpreadResidueCount (total restrict restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gap (a b : PTm n) := code (re a - re b) (im a - im b)

ipra_subst gap

theorem young (a b t : PTm n) :
    Γ ⊢[PRAAx] le (t*normSq a)
      ((t+one)*normSq b+t*(t+one)*normSq (gap a b)) := by
  refine le_of_eq_add (d := normSq (gap b (scale t (gap a b)))) ?_
  apply deriveNat
  simp only [Q.mk_add,Q.mk_mul,Q.mk_one,map_add,map_mul,map_one,gap,scale,normSq_eval,
    ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,
    ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_sub]
  ring

def row (B : PTm 2) (d s y : PTm n) :=
  ap2 (sumF (normSq B)) (d*d) (pairT d (pairT s y))

def coefficient (B : PTm 2) : PTm 2 := row B (fstT (sndT (var 1))) (var 0) (var 1)

def energy (B f h : PTm 2) (G y z u : PTm n) :=
  total (restrict (coefficient B) f) h G (pairT y z) u

ipra_subst row
ipra_subst energy

theorem read (B : PTm 2) (s y : PTm n) :
    inst2 (coefficient B) s y = row B (fstT (sndT y)) s y := by
  simp only [inst2,coefficient,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem sum_young (A B : PTm 2) (N x t : PTm n) :
    Γ ⊢[PRAAx] le (t*ap2 (sumF (normSq A)) N x)
      ((t+one)*ap2 (sumF (normSq B)) N x+t*(t+one)*ap2 (sumF (normSq (gap A B))) N x) := by
  ipra_sum_lin on N [_hi]
  simp only [inst2,ComplexLogarithmRemainder.subst_normSq,subst_gap]
  exact young _ _ _

theorem row_young (A B : PTm 2) (s y t : PTm n) :
    Γ ⊢[PRAAx] le (t*inst2 (coefficient A) s y)
      ((t+one)*inst2 (coefficient B) s y+t*(t+one)*inst2 (coefficient (gap A B)) s y) := by
  rw [read,read,read]
  exact sum_young _ _ _ _ _

theorem compare (A B f h : PTm 2) (G y z u t : PTm n) :
    Γ ⊢[PRAAx] le (t*energy A f h G y z u)
      ((t+one)*energy B f h G y z u+t*(t+one)*energy (gap A B) f h G y z u) := by
  unfold energy total
  ipra_sum_lin on G [_hs]
  ipra_rw [restrict_at (restrict (coefficient A) f) h _ _ _,
    restrict_at (restrict (coefficient B) f) h _ _ _,restrict_at (restrict (coefficient (gap A B)) f) h _ _ _,
    restrict_at (coefficient A) f _ _ _,restrict_at (coefficient B) f _ _ _,
    restrict_at (coefficient (gap A B)) f _ _ _]
  exact le_congr (by simp only [Syn.shift]; ipra_ring) (by simp only [Syn.shift]; ipra_ring)
    (mul_le_mul_left (inst2 h (var 0) (Syn.shift u)*inst2 f (var 0) (Syn.shift z))
      (row_young A B (var 0) (Syn.shift y) (Syn.shift t)))

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy
